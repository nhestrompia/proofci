#!/usr/bin/env python3
import json, shutil, subprocess, sys, tempfile
from pathlib import Path

def run(cmd):
    cp=subprocess.run(cmd,text=True,capture_output=True)
    return {'exit':cp.returncode,'stdout':cp.stdout,'stderr':cp.stderr}

def main():
    sp=Path(sys.argv[1]); case=sys.argv[2]; receipt=sp/'results'/f'{case}-exact-receipt.bin'; image=(sp/'results/image-id.txt').read_text().strip()
    results=[]
    # Tamper one byte in the cryptographic portion, before the embedded journal.
    tampered=sp/'results'/f'{case}-exact-receipt-tampered.bin'
    data=bytearray(receipt.read_bytes()); data[1024] ^= 1; tampered.write_bytes(data)
    envcmd=['cargo','risczero','verify','--path',str(tampered),image]
    r=run(envcmd); results.append({'test':'tampered receipt bytes','expected':'cryptographic verification failure','passed':r['exit']!=0,'detail':(r['stdout']+r['stderr']).strip()[-500:]})
    mutations={
      'stale-source-edit':('candidate','src/constants.ts','99n','98n'),
      'stale-proof-edit':('candidate','proofci/Proofs.lean','theorem','theorem -- spike-edit\ntheorem'),
      'stale-policy-edit':('candidate','proofci.yaml','version:','# spike-edit\nversion:'),
    }
    for name,(side,rel,old,new) in mutations.items():
        with tempfile.TemporaryDirectory(dir=sp/'results') as td:
            ev=Path(td)/'evidence'; shutil.copytree(sp/'evidence',ev)
            roots={'base':ev/'base','candidate':ev/('head-failing' if case=='failing' else 'head-clean')}
            p=roots[side]/rel; text=p.read_text()
            if old not in text: raise RuntimeError(f'mutation marker {old} absent in {p}')
            p.write_text(text.replace(old,new,1))
            r=run([sys.executable,str(sp/'tools/verify_receipt.py'),str(receipt),image,str(ev),case])
            try: detail=json.loads(r['stdout']); bad=[k for k,v in detail.get('checks',{}).items() if not v]
            except Exception: bad=[]
            results.append({'test':name,'expected':'semantic staleness rejection','passed':r['exit']!=0,'failed_checks':bad,'detail':r['stdout'][-500:]})
    out=sp/'results'/f'{case}-exact-negative-tests.json'
    out.write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps(results,indent=2))
    return 0 if all(x['passed'] for x in results) else 1
if __name__=='__main__': raise SystemExit(main())
