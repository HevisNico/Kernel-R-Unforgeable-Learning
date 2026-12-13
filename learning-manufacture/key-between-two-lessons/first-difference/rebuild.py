"""Rebuild both compact fixtures from a local checkout, in memory, and compare."""
import csv
import json
from pathlib import Path
import sys

def compact(folder):
    words = {}
    for i in range(1,101):
        name = f't4s1_r{i:03}'
        with (folder/'runs'/(name+'.csv')).open() as f:
            rows = list(csv.DictReader(f))
        assert [int(r['pulse']) for r in rows] == list(range(24))
        words[name] = [''.join('F' if r['fired']=='1' else 's' for r in rows),
                       rows[3]['vq_min'],rows[23]['vmem1'],rows[23]['fire_latency']]
    for line in (folder/'t4_words_workers.txt').read_text().splitlines():
        if line.strip():
            name,w = line.split()
            assert name not in words
            words[name] = [w,'-','-','-']
    header = 'id word vq_min_3 vmem1_23 fire_latency_23'.split()
    yield 't4.tsv', ['\t'.join(header)]+['\t'.join([n]+words[n]) for n in sorted(words)]
    path = folder/'order'/'results'
    truth = {}
    for line in (path/'TRUTH_STORY_ALL.txt').read_text().splitlines():
        if line.strip():
            _,name,data = line.split(maxsplit=2)
            truth[name] = json.loads(data)['story']
    lines = []
    for line in (path/'VERIFY_ALL.txt').read_text().splitlines():
        if line.strip():
            _,name,*v = line.split()
            lines.append(' '.join([name,truth.pop(name)]+v))
    assert not truth
    yield 'race40.txt',lines

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for filename,lines in compact(Path(sys.argv[1])/'research'/'noise-decided-key'):
        assert lines==(Path(__file__).parent/filename).read_text().splitlines(),filename
        print(filename,'identical')
