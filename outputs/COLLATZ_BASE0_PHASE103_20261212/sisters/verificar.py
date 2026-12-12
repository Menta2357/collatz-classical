import json
from pathlib import Path
V=json.loads(Path(__file__).with_name('libros.json').read_text())
for tag,p in V.items():
 for e in p['books']:
    x,a=e['src']; y,b=e['dst']; n,o,c=e['book']
    assert a%(1<<n)==0 and (1<<n)*y==3**o*x+c and (1<<n)*b==3**o*a
    assert len(e['word'])==n and e['word'].count('O')==o
    z=y
    for bit in reversed(e['word']):
        if bit=='E': z*=2
        else:
            assert (2*z-1)%3==0
            z=(2*z-1)//3
            assert z%2
    assert z==x
 print(tag, len(p['books']), 'libros PASS')
