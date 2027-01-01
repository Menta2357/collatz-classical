"""Admission and an explicit parameter for any requested finite odd run.
Read-only companion to the Lean certificates. No enumeration of orbits or seeds.
"""
import argparse
from math import gcd
from pathlib import Path
from runpy import run_path

prefixes = run_path(str(Path(__file__).with_name("check.py")))
check = prefixes["check"]


def avoids(b, step, bad, m):
    return (b-bad) % gcd(step, m) != 0


def geometry(a, step):
    check(avoids(a,step,28,32), "old support", a)
    check(avoids(a,step,-2,16384), "rank", a)
    check(avoids(a,step,-1,8192), "reserve", a)
    check(step % 4 == 0, "neighbor parity", a)
    if a%4 == 0:
        n, delta = 9*(a//4)+1, 9*(step//4)
        check(avoids(n,delta,0,8) and avoids(n,delta,2,16), "neighbor 0", a)
    if a%4 == 1:
        n, delta = 81*(a//4)+25, 81*(step//4)
        check(avoids(n,delta,0,128) and avoids(n,delta,32,256), "neighbor 1", a)


def witness(row, h):
    a0,k,s0,b = row
    step = 1 << k
    modulus = 1 << (h+2)
    target = 3 if h % 2 == 0 else 1
    q = ((target << h)-s0-1)*pow(b,-1,modulus) % modulus
    if (a0+step*q+1)%3 == 0:
        q += modulus
    dq = 3*modulus
    a,da = a0+step*q,step*dq
    c,dc = (s0+b*q+1) >> h, b*dq >> h
    check((a+1)%3 and da%3==0, "ternary", a0)
    check((c << h)==s0+b*q+1 and (dc << h)==b*dq, "reservation", a0)
    check(c%4==target and dc%4==0, "phase", a0)
    d,dd = 3**h*c,3**h*dc
    check(d%4==3 and dd%4==0, "direct", a0)
    return a,da,q,dq,(3*d-1)//4,3*dd//4


def main(h):
    check(h>=0, "nonnegative h required")
    rows=prefixes["read"]()
    for a0,k,s0,b in rows:
        geometry(a0,1<<k)
        check(a0%32 != 15 and b%2==1, "disjointness", a0)
    geometry(15,32)
    print("All 27 prefix classes and 15 mod 32 satisfy the non-ternary membership checks.")
    print("h prefix index indexStep q qStep terminal terminalStep")
    for row in rows:
        print(h,row[0],*witness(row,h))


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("h",type=int,nargs="?",default=0)
    main(cli.parse_args().h)
