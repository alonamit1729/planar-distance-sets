cd /home/user/planar-distance-sets/arithmetic-rigidity/code/C/p4
( time gp -q p4_exceptional.gp ) > ../../R/p5/rerun_p4_exceptional.log 2>&1
( time gp -q -s 2000000000 p4_scan.gp ) > ../../R/p5/rerun_p4_scan.log 2>&1
