sym bits 5 attrs 0 top 1
origin 0 1 1
order 4 0 3 1 2
fail 0 1
assume e3
edge 0 1 1
case e0 : 0>0
edge 0 2 1
case e1 : 0>0
query left 1 0
query right 2 0
query absent-left no 1 0
query both 1 0 & 2 0
query stable
query stuck no
