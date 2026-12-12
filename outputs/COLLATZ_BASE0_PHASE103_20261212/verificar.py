from pathlib import Path
import json
d=json.loads(Path(__file__).with_name('libros.json').read_text())
for e in d['edges']:
    A,a=e['start']; B,b=e['end']
    n,o,c=e['n'],e['odd'],e['add']
    assert a%(1<<n)==0 and (1<<n)*B==3**o*A+c and (1<<n)*b==3**o*a
    assert len(e['word'])==n and e['word'].count('O')==o
    h=B
    for bit in reversed(e['word']):
        if bit=='E':
            h*=2
        else:
            assert (2*h-1)%3==0
            h=(2*h-1)//3
            assert h%2
    assert h==A
    print(e['name'],n,o,c,'PASS')
