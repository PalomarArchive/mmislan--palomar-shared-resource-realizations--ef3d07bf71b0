"""Portable isolated TeX build; never regenerates sources or ancillary evidence."""
import argparse,hashlib,json,re,shutil,subprocess,tempfile,zlib
from pathlib import Path

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tex',default='pdflatex')
    parser.add_argument('--output',type=Path)
    parser.add_argument('--report',type=Path)
    args=parser.parse_args()
    root=Path(__file__).resolve().parents[1]
    paper=root/'paper'
    tex=shutil.which(args.tex)
    if not tex:raise SystemExit('pdflatex is required; supply --tex for another installation')
    with tempfile.TemporaryDirectory(prefix='shared-resource-tex-') as tmp:
        build=Path(tmp)
        for _ in range(3):
            result=subprocess.run([tex,'-interaction=nonstopmode','-halt-on-error',
                '-no-shell-escape','-output-directory',str(build),'main.tex'],cwd=paper,
                capture_output=True,text=True,encoding='utf8',errors='replace',timeout=60)
            if result.returncode:raise SystemExit(result.stdout[-5000:]+result.stderr[-1000:])
        log=(build/'main.log').read_text(encoding='utf8',errors='replace')
        bad=[]
        for pattern in [r'LaTeX Warning: (Reference|Citation) .* undefined',
            r'There were undefined references',r'Rerun to get',r'Overfull \\hbox',
            r'Overfull \\vbox',r'^! ',r'not enough space on the disk']:
            bad.extend(log[match.start():match.start()+200].splitlines()[0]
                       for match in re.finditer(pattern,log,re.M))
        raw=(build/'main.pdf').read_bytes()
        for match in re.finditer(rb'stream\r?\n',raw):
            end=raw.find(b'endstream',match.end())
            try:data=zlib.decompress(raw[match.end():end])
            except zlib.error:continue
            for offset in re.finditer(rb'(-?\d+(?:\.\d+)?)\s+(-?\d+(?:\.\d+)?)\s+T[dD]\b',data):
                if max(abs(float(offset.group(1))),abs(float(offset.group(2))))>2000:
                    bad.append('Off-page text offset')
        if bad:
            if args.report:args.report.with_suffix('.failed.log').write_text(log,encoding='utf8')
            raise SystemExit('\n'.join(bad))
        output=args.output or paper/'main.pdf'
        output.parent.mkdir(parents=True,exist_ok=True)
        output.write_bytes(raw)
        pages=re.search(r'Output written on .*\.pdf \((\d+) pages',log)
        report={'pdf':str(output),'sha256':hashlib.sha256(raw).hexdigest(),
            'pages':int(pages.group(1)) if pages else None,'tex_build':'PASS',
            'undefined_references':False,'overfull_boxes':False,
            'off_page_text_offsets':False,'visual_review':'PENDING',
            'lean_executed':False,'source_sha256':hashlib.sha256((paper/'main.tex').read_bytes()).hexdigest()}
        if args.report:args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
        print(json.dumps(report))

if __name__=='__main__':main()
