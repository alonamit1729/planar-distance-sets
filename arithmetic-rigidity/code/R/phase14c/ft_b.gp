read("/home/user/planar-distance-sets/arithmetic-rigidity/code/R/phase14c/field_test.gp");
{ foreach([y^5-y^4-4*y^3+3*y^2+3*y-1, y^5-5*y^3+4*y-1, y^5-2*y^4-3*y^3+5*y^2+y-1, y^5-y^4-5*y^3+4*y^2+3*y-1], pf, run(pf, 4, [[1,4],[2,3]]));
  foreach([y^6-y^5-7*y^4+2*y^3+7*y^2-2*y-1, y^6-y^5-5*y^4+4*y^3+6*y^2-3*y-1], pf, run(pf, 3, [[1,5],[2,4]])); }
quit
