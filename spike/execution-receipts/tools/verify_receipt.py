#!/usr/bin/env python3
import hashlib, json, os, subprocess, sys, time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent))
from extract_journal import extract

ACTION='nhestrompia/proofci@c6820b0ea57ae553edd53a35c52b1ee18211a905'
IMAGE='ghcr.io/nhestrompia/proofci-toolchain@sha256:a9244188c54bcf9244c52e52c6ca6316f88e602d68a29a80e66fd79959d1bc77'

def digest_tree(root):
    root=Path(root); h=hashlib.sha256()
    for p in sorted((x for x in root.rglob('*') if x.is_file()), key=lambda x: str(x.relative_to(root)).encode()):
        rel=str(p.relative_to(root)).encode(); data=p.read_bytes()
        h.update(len(rel).to_bytes(8,'big')); h.update(rel)
        h.update(len(data).to_bytes(8,'big')); h.update(data)
    return h.hexdigest()

def verify_crypto(receipt,image_id):
    env=dict(os.environ); env['PATH']=str(Path.home()/'.cargo/bin')+os.pathsep+env.get('PATH','')
    t=time.monotonic(); cp=subprocess.run(['cargo','risczero','verify','--path',str(receipt),image_id],text=True,capture_output=True,env=env)
    return {'ok':cp.returncode==0,'seconds':time.monotonic()-t,'stdout':cp.stdout.strip(),'stderr':cp.stderr.strip(),'exit':cp.returncode}

def main():
    receipt=Path(sys.argv[1]); image_id=sys.argv[2]; evidence=Path(sys.argv[3]); case=sys.argv[4]
    crypto=verify_crypto(receipt,image_id)
    out={'receipt':str(receipt),'cryptographic_verify':crypto}
    if not crypto['ok']:
        out['semantic_status']='not checked: receipt verification failed'
        print(json.dumps(out,indent=2)); return 2
    try:
        journal,raw,offset=extract(receipt)
    except SystemExit as e:
        out['semantic_status']=str(e); print(json.dumps(out,indent=2)); return 3
    candidate='head-failing' if case=='failing' else 'head-clean'
    report='ts-failing-report.json' if case=='failing' else 'ts-clean-report.json'
    checks={
      'case': journal.get('case')==case,
      'base_manifest_sha256': journal.get('base_manifest_sha256')==digest_tree(evidence/'base'),
      'candidate_manifest_sha256': journal.get('candidate_manifest_sha256')==digest_tree(evidence/candidate),
      'report_sha256': journal.get('report_sha256')==hashlib.sha256((evidence/'reports'/report).read_bytes()).hexdigest(),
      'action_ref': journal.get('action_ref')==ACTION,
      'report_consistent': journal.get('report_consistent') is True,
      'behavior_matches_report': journal.get('behavior_matches_report') is True,
      'pricing_evidence_matches_report': journal.get('pricing_evidence_matches_report') is True,
      'tick_spacing_evidence_matches_report': journal.get('tick_spacing_evidence_matches_report') is True,
    }
    if case=='failing': checks['verdict']=journal.get('receipt_verdict')=='fail-behavior'
    elif journal.get('full_behavior_corpus'): checks['verdict']=journal.get('receipt_verdict')=='pass-full-behavior'
    else: checks['verdict']=journal.get('receipt_verdict')=='pass-prefix-only'
    if case=='clean' and not journal.get('full_behavior_corpus'):
        checks.pop('report_consistent',None)
    out.update({'journal_offset':offset,'journal_bytes':len(raw),'journal':journal,'checks':checks,'semantic_status':'pass' if all(checks.values()) else 'fail'})
    print(json.dumps(out,indent=2))
    return 0 if all(checks.values()) else 4
if __name__=='__main__': raise SystemExit(main())
