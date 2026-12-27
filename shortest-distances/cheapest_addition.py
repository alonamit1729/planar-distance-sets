#!/usr/bin/env python3
"""Cheapest single lattice point to add to hexagons and discs of Z[omega].

Prints, for each set: (points, distances, least number of new distances that
one added neighbouring lattice point creates, number of runs in one lattice
direction).  The number of runs is the upper bound of the lemma "Adding a
neighbour" of the note; the true cost is much smaller.

Usage: python3 cheapest_addition.py
"""
import sys, math
def N(a,b): return a*a-a*b+b*b
def disc(T, c=(0,0), scale=1):
    # points z with N(scale*z - c) <= T
    R=int(math.sqrt(T)*1.2/scale)+3
    return {(a,b) for a in range(-R,R+1) for b in range(-R,R+1) if N(scale*a-c[0],scale*b-c[1])<=T}
def hexa(k):
    return {(a,b) for a in range(-k,k+1) for b in range(-k,k+1) if abs(a-b)<=k}
def dset(S):
    S=list(S); D=set()
    for i,p in enumerate(S):
        for q in S[:i]: D.add(N(p[0]-q[0],p[1]-q[1]))
    return D
def cheapest(S):
    D=dset(S)
    nb={(p[0]+u,p[1]+v) for p in S for u,v in ((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1))}-S
    best=min(len({N(q[0]-p[0],q[1]-p[1]) for p in S}-D) for q in nb)
    runs=sum(1 for p in S if (p[0]-1,p[1]) not in S)
    return len(S),len(D),best,runs
for k in (2,4,6,8,10,14,18):
    print('hexagon',k,cheapest(hexa(k)),flush=True)
for T in (25,49,100,196,300,400,625):
    print('disc',T,cheapest(disc(T)),flush=True)
for T in (100,331,1000,3000):   # about a triangle centre: scale by 3, centre (1,2)-type
    print('disc about triangle centre',T,cheapest(disc(T,(1,2),3)),flush=True)
