env 1
fields rank:1
key +rank
routers 3
origin 0 : rank=0
origin 1 e0 : rank=1
edge 0 2
case rank.0 : rank.0=1
case true : rank.0=0
query zero some 2{rank=0}
