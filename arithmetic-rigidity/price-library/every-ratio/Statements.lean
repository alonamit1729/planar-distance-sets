/-
The published theorems of Price's library, printed with every implicit argument. `check.sh` prints
them once against the unmodified library and once against the extended one, and the two prints
must be identical.
-/
import Erdos89
set_option pp.all true
#check @Erdos89.first_box_finite
#check @Erdos89.first_box
#check @Erdos89.degree_bound
#check @Erdos89.box_improvement
#check @Erdos89.terminal_bound
#check @Erdos89.planar_bound
#check @Erdos89.erdos_89
#check @Erdos89.erdos_89_finset
#check @Erdos89.erdos_89_theta
