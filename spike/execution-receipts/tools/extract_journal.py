#!/usr/bin/env python3
import json, sys
from pathlib import Path

def extract(path):
    b=Path(path).read_bytes()
    marker=b'"receipt_verdict"'
    at=b.rfind(marker)
    pos=b.rfind(b'{',0,at) if at >= 0 else -1
    if pos < 0:
        marker=b'{"probe":true'
        pos=b.rfind(marker)
    if pos < 0: raise SystemExit('journal JSON marker not found')
    # commit_slice writes raw journal bytes. In the bincode receipt they are preceded
    # by their u64 byte length; use that as a consistency check when present.
    text=None; used=0
    try:
        declared=int.from_bytes(b[pos-8:pos],'little') if pos >= 8 else 0
        if declared > 0 and pos + declared <= len(b):
            text=b[pos:pos+declared]
            obj=json.loads(text.decode('utf-8'))
            used=len(text)
        else:
            obj,used=json.JSONDecoder().raw_decode(b[pos:].decode('utf-8'))
            text=b[pos:pos+used]
    except Exception as e:
        raise SystemExit(f'journal JSON did not parse at offset {pos}: {e}')
    if pos >= 8:
        declared=int.from_bytes(b[pos-8:pos],'little')
        if declared != len(text):
            print(json.dumps({'warning':'journal length prefix mismatch','declared':declared,'parsed':len(text),'offset':pos}))
    return obj,text,pos

if __name__=='__main__':
    obj,raw,pos=extract(sys.argv[1])
    if len(sys.argv)>2: Path(sys.argv[2]).write_bytes(raw)
    print(json.dumps({'offset':pos,'bytes':len(raw),'journal':obj},indent=2))
