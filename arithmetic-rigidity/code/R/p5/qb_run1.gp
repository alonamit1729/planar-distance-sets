read("quartic_brute.gp");
test(y^2-y-4, 2*y+5, 1000, 1000);
test(y^2-y-4, 2*y+5, 40000, 25);
test(y^2-y-3, 2, 1000, 1000);
test(y^2-3, 1, 1000, 1000);
test(y^2-y-1, y+2, 1000, 1000);
quit
