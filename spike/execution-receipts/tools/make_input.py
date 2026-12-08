#!/usr/bin/env python3
import json, sys, struct, subprocess, hashlib
from pathlib import Path

def files(root):
    return [{'path':str(p.relative_to(root)),'text':p.read_text()} for p in sorted(root.rglob('*')) if p.is_file()]

def encode_files(root):
    fs=files(root)
    out=struct.pack("<I",len(fs))
    for f in fs:
        p=f["path"].encode(); b=f["text"].encode()
        out += struct.pack("<I",len(p))+p+struct.pack("<I",len(b))+b
    return out

def corpus(sp, seed, limit=None):
    raw=subprocess.check_output(["node",str(sp/"tools/gen_corpus.mjs"),str(seed),"200"],text=True)
    vals=[int(x) for x in json.loads(raw)]
    if limit == -1: vals=[990 if seed == 1 else 26166669]
    elif limit is not None: vals=vals[:limit]
    payload=struct.pack("<I",len(vals))+b"".join(int(v).to_bytes(16,"little",signed=True) for v in vals)
    return payload

def frame(payload):
    return struct.pack("<I",len(payload))+payload

def main():
    sp=Path(sys.argv[1]); case=sys.argv[2]; limit=int(sys.argv[3]) if len(sys.argv)>3 else None
    candidate='head-failing' if case=='failing' else 'head-clean'
    report='ts-failing-report.json' if case=='failing' else 'ts-clean-report.json'
    distilled=json.loads(subprocess.check_output([sys.executable,str(sp/'tools/distill_report.py'),str(sp/'evidence/reports'/report)],text=True))
    prov=json.loads((sp/'evidence/provenance.json').read_text())
    out={
      'schema':2,'case':case,'base_commit':prov['base_commit'],'head_commit':prov['head_commit'],
      'package_path':'benchmarks/ts-real-failing' if case=='failing' else 'benchmarks/ts-real',
      'proofci_image':prov['image'],
      'report_sha256':hashlib.sha256((sp/'evidence/reports'/report).read_bytes()).hexdigest(),
      'action_ref':'nhestrompia/proofci@c6820b0ea57ae553edd53a35c52b1ee18211a905',
      'report':distilled,
    }
    data=json.dumps(out,separators=(',',':')).encode()
    suffix=f"-{limit}" if limit is not None else ""
    target=sp/'results'/f'{case}{suffix}-input.json'
    target.write_bytes(data)
    frame_path=sp/'results'/f'{case}{suffix}-input.frame'
    frame_path.write_bytes(frame(data)+frame(encode_files(sp/'evidence/base'))+frame(encode_files(sp/'evidence'/candidate))+frame(corpus(sp,1,limit))+frame(corpus(sp,2,limit)))
    print(target, len(data), frame_path)

if __name__=='__main__': main()
