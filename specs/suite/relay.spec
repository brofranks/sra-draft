sym bits 2 attrs 0 top 2
origin 1 1 1 1 1 1 1
edge 0 1 1
case : 1>0
edge 1 0 1
case : 1>0
edge 2 3 1
case : 1>0
edge 3 2 1
case : 1>0
edge 0 4 1
case e0 : 1>0
edge 2 4 1
case e1 : 1>0
edge 4 5 1
case : 0>0
edge 5 6 1
case : 1>0
edge 6 5 1
case : 1>0
query feed-left 0 1 & 2 0 & 4 0 & 5 0 & 6 1
query feed-right 0 0 & 2 1 & 4 0 & 5 0 & 6 1
query both-silent 0 0 & 2 0 & 4 0
query downstream-direct 0 1 & 2 1 & 5 1
query downstream-conflict 4 0 & 5 1
query absent-feed no 4 0
query stuck no
