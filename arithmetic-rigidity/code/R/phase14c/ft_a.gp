read("/home/user/planar-distance-sets/arithmetic-rigidity/code/R/phase14c/field_test.gp");
{ foreach([y^3-y^2-2*y+1, y^3-3*y-1, y^3-y^2-3*y+1, y^3-4*y-1], pf, run(pf, 8, [[2,1],[1,2]]));
  foreach([y^4-y^3-3*y^2+y+1, y^4-4*y^2+2, y^4-y^3-4*y^2+4*y+1, y^4-2*y^3-3*y^2+4*y+1, y^4-6*y^2+4], pf, run(pf, 6, [[2,2],[1,3]])); }
quit
