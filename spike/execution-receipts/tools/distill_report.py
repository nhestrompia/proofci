#!/usr/bin/env python3
import json, sys
from pathlib import Path

def distill(report_path):
    r=json.loads(Path(report_path).read_text())
    behavior=[]
    for b in r.get('behavior',[]):
        ev=(b.get('evidence') or [{}])[0]
        inp=(ev.get('input') or [{}])[0].get('value','')
        behavior.append({
            'function':b['function'],'count':b['count'],'tested':b.get('tested',0),'accepted':b.get('accepted',False),
            'first_input':inp+'n','base_outcome':ev.get('baseOutcome',''),'head_outcome':ev.get('headOutcome','')})
    ctx=r['replay_context']
    return {
        'passed':r['passed'],'policy_source':r['policy_source'],'invalid_contract':r['invalid_contract'],
        'guarantees':[{'status':g['status'],'required':g.get('required',True)} for g in r['guarantees']],
        'behavior':behavior,
        'replay_base':ctx['base'],'replay_head':ctx['head'],'replay_path':ctx['path'],'replay_image':ctx['image'],
        'verifier_seconds_x10':round(r['timings_seconds']['total']*10)}

if __name__=='__main__':
    print(json.dumps(distill(sys.argv[1]),separators=(',',':')))
