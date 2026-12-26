from compare import *
L=[l.split() for l in gzip.open(T+'data/catalogs/d7/n6.txt.gz','rt') if l[0]!='#']
R=[[pt(l[1],s) for s in l[2:]] for l in L if l[0]=='R']
hit,rows=test('(6,7) known rigid',R)
pickle.dump((hit,rows),open('cmp7.pkl','wb'))
