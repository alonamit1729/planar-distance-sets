read("chev.gp"); PB = 300000;
v = one(y^2-13, -2*y-2, 1); print("disc -507 (1,1,0): kappa^2 = ", precision(v[16],12), " ratio ", precision(v[18],8));
v = one(y^3+y^2+2*y-1, -3, 1); print("disc -22707 (1,0,1): kappa^2 = ", precision(v[16],12), " ratio ", precision(v[18],8));
v = one(y^3-4*y-1, y^2+y-6, 1); print("disc 52441 (2,1,0): kappa^2 = ", precision(v[16],12), " ratio ", precision(v[18],8));
v = one(y^2-5, -1-2*y, 1); print("disc -475: kappa^2 = ", precision(v[16],12));
