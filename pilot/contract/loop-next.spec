env 1
fields rank:1
key +rank
routers 3
origin 0 : rank=1
origin 1 : rank=0
origin 2 e0 : rank=1
edge 0 0
case rank.0 : rank.0=1
case true : rank.0=0
edge 1 1
case rank.0 : rank.0=1
case true : rank.0=0
query low some 0{rank=0}
query high some 0{rank=1}
query both some 0{rank=0} 1{rank=0}
query lone no 0{rank=1}
