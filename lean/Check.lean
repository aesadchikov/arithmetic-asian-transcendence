import AsianOption

#check AsianOption.discreteAsian_of_maillet_of_tailIdentity
#print axioms AsianOption.price_secondDeriv_of_density
#print axioms AsianOption.leading_tail_polynomial_eq_zero
#print axioms AsianOption.zeroSlack_expPolyDerivative
#print axioms AsianOption.extract_euler_ode
#print axioms AsianOption.noGevreyBound_of_gaussian
#print axioms AsianOption.discreteAsian_of_maillet_of_tailIdentity

#check AsianOption.discreteAsian_of_tailIdentity
#print axioms AsianOption.eulerMaillet
#print axioms AsianOption.price_secondDeriv
#print axioms AsianOption.discreteAsian_of_tailIdentity

#print axioms AsianOption.normalizedDensity_relation_of_priceODE
#print axioms AsianOption.tendsto_exp_mul_iteratedDeriv_of_circle_bound
#print axioms AsianOption.complexLogAverageDensity_eq_terminalMixture

#print axioms AsianOption.normalizedDensity_eq_shiftedIntegral
#print axioms AsianOption.earlierRatios_translate
#print axioms AsianOption.fixingRate_last
#print axioms AsianOption.norm_centeredGaussianKernel_le

#print axioms AsianOption.norm_tailFactor_sub_taylor_le

#print axioms AsianOption.normalizedDensity_eq_tailFactor_integral

#print axioms AsianOption.norm_shifted_integrand_remainder_le

#print axioms AsianOption.eval_tailCoeffPolynomial
#print axioms AsianOption.tailCoeffPolynomial_coeff_top
#print axioms AsianOption.integral_centeredGaussianKernel_tilt
#print axioms AsianOption.norm_integral_shifted_remainder_le
#print axioms AsianOption.eventually_shiftedRatioSum_le_tailTaylorRadius
#print axioms AsianOption.norm_integral_shifted_taylorTerm_le
#print axioms AsianOption.integral_norm_shifted_terminal_le
#print axioms AsianOption.integral_norm_dominantFixing_le
#print axioms AsianOption.tendsto_scaled_eval_of_relation
#print axioms AsianOption.finiteTail_coeff_eq_zero
#print axioms AsianOption.iteratedDeriv_finiteTailEval
#print axioms AsianOption.finiteTail_ode_coeff_eq_zero

#print axioms AsianOption.norm_integral_shifted_sub_taylor_le
#print axioms AsianOption.integral_shiftedTaylorTerm_eq
#print axioms AsianOption.normalizedFiniteTail_slowCoeff
#check (AsianOption.discreteAsian : AsianOption.DiscreteAsianTheorem)

/-- info: 'AsianOption.discreteAsian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AsianOption.discreteAsian
