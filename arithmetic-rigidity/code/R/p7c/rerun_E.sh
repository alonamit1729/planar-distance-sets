#!/bin/sh
# reviewer phase 7: rerun of E's cheap scripts (outputs here, compared with ../../E/*.log)
E=../../E
export PYTHONDONTWRITEBYTECODE=1
(for m in 2 3 4 5 6 7; do python3 $E/lg_quadratic.py 0 5 $m 10000000; done) > rerun_lg_quadratic_m5.log 2>&1
(for m in 2 3 4 6 8; do python3 $E/lg_quadratic.py 1 6 $m 10000000; done) > rerun_lg_quadratic_m23.log 2>&1
(python3 $E/pcm_zeta.py 12 2 18 12; python3 $E/pcm_zeta.py 12 3 18 12) > rerun_pcm_zeta12_p2p3.log 2>&1
python3 $E/pcm_zeta.py 12 11 18 12 > rerun_pcm_zeta12_p11.log 2>&1
(python3 $E/pcm_zeta.py 5 5 18 12; python3 $E/pcm_zeta.py 5 11 18 12; python3 $E/pcm_zeta.py 5 2 18 12) > rerun_pcm_zeta5.log 2>&1
python3 $E/check_equidist_lemmaE.py > rerun_check_equidist_lemmaE.log 2>&1
echo done > rerun_E.done
