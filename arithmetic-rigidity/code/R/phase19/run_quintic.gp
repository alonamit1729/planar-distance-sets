read("scan.gp"); LOGF = "fields_quintic.log"; PB = 2000;
\\ quintic F: signature (1,2) (1609, 1649, 1777, 2209...), (3,1) (-4511, -4903...), totally real (14641, 24217); sextic F of signature (2,2),(4,1),(0,3 skipped),(6,0)
pols = [y^5-y^3-y^2+y+1, y^5-y^4+y^2-y+1, y^5-y^3-2*y^2+1, y^5-y-1, y^5-y^3+y^2+y-1, y^5-y^4-y^3+y^2-1 , y^5-y^4-4*y^3+3*y^2+3*y-1, y^5-5*y^3-y^2+3*y+1];
scan(pols, 1, 0);
report();
