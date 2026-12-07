# Equal-key offers with different communities, an origin tying with edges, absence, and a
# correlation between a preference bit and a community (assume).
env 6
fields lp:4 len:3 comm:2
key -lp +len
routers 4
assume !e4 | e5
origin 0 e0 : lp=5 len=1 comm=[1 0]
origin 1 e1 : lp=[e4 0 1 0] len=1 comm=[0 1]
origin 2 e2 : lp=5 len=2 comm=[e5 e5]
edge 0 2
case true : len+=1
edge 1 2
case e3 : len+=1
edge 2 3
case comm.0 : lp=7 len+=1
case true : len+=1
query first some 2{comm.0}
query second some 2{comm.1}
query both no 2{comm.0,comm.1}
query none some !2{}
query down some 3{lp=7}
query corr some 3{lp>=5,comm.1} !2{comm.0}
