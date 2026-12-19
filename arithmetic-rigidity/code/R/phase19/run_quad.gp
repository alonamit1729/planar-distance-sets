read("scan.gp"); LOGF = "fields_quad.log";
pols = []; for (D = 2, 110, if (issquarefree(D), pols = concat(pols, [y^2 - D])));
scan(pols, 5, 1);
report();
