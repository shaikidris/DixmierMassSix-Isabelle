theory Bivariate_Multiplicity_Ratios
  imports Poisson_Bracket_Structure "HOL-Computational_Algebra.Field_as_Ring"
    "HOL-Computational_Algebra.Polynomial_Factorial" Wronskian_Root_Orders
begin

text \<open>Bivariate prime multiplicity, cross-derivative ratios, common power roots,
univariate two-bracket divisibility, and homogeneous centralizer polynomiality.\<close>

section \<open>Bivariate Prime Multiplicity\<close>

lemma prime_multiplicity_finite:
  fixes R p :: "complex bivariate"
  assumes hR: "R\<noteq>0" and hp: "prime_elem p"
  shows "finite {n. p^n dvd R}"
  by (rule finite_divisor_powers[OF hR]) (use hp in \<open>simp add: prime_elem_def\<close>)

lemma bivariate_scalar_unit:
  assumes "c\<noteq>0"
  shows "is_unit ([:[:c:]:]::complex bivariate)"
  by (subst Polynomial.is_unit_const_poly_iff) (rule Polynomial.is_unit_triv[OF assms])

lemma multiplicity_C_ne_zero:
  fixes p :: "complex bivariate"
  assumes "c\<noteq>0"
  shows "multiplicity p [:[:c:]:]=0"
  by (rule multiplicity_unit_right[OF bivariate_scalar_unit[OF assms]])

lemma multiplicity_power_ratio:
  fixes B R p :: "complex bivariate"
  assumes hB: "B\<noteq>0" and hR: "R\<noteq>0" and hc: "c\<noteq>0"
    and hpower: "B^m=[:[:c:]:]*R^omega"
    and hp: "prime_elem p"
  shows "m*multiplicity p B=omega*multiplicity p R"
proof -
  have scalar_nz: "([:[:c:]:]::complex bivariate)\<noteq>0" using hc by simp
  have power_nz: "R^omega\<noteq>0" using hR by simp
  have "multiplicity p (B^m)=multiplicity p ([:[:c:]:]*R^omega)"
    using hpower by (rule arg_cong)
  then show ?thesis
    by (simp only: prime_elem_multiplicity_power_distrib[OF hp hB]
      prime_elem_multiplicity_mult_distrib[OF hp scalar_nz power_nz]
      multiplicity_C_ne_zero[OF hc]
      prime_elem_multiplicity_power_distrib[OF hp hR] multiplicity_C_ne_zero[OF hc]
      mult_zero_left add_0)
qed

lemma bivariate_prime_power_decomposition:
  fixes R p :: "complex bivariate"
  assumes hR: "R\<noteq>0" and hp: "prime_elem p"
  obtains F where "R=p^multiplicity p R*F" "\<not>p dvd F"
  by (rule multiplicity_decompose'[OF hR]) (use hp that in \<open>auto simp: prime_elem_def\<close>)

lemma multiplicity_dvd_of_scalar_proper_power:
  fixes R S p :: "complex bivariate"
  assumes hR: "R\<noteq>0" and hd: "1<d" and hc: "c\<noteq>0"
    and hpower: "R=[:[:c:]:]*S^d" and hp: "prime_elem p"
  shows "d dvd multiplicity p R"
proof -
  have hS: "S\<noteq>0" using hR hd hpower by auto
  have scalar_nz: "([:[:c:]:]::complex bivariate)\<noteq>0" using hc by simp
  have power_nz: "S^d\<noteq>0" using hS by simp
  have transport: "multiplicity p R=multiplicity p ([:[:c:]:]*S^d)"
    using hpower by (rule arg_cong)
  have equal: "multiplicity p R=d*multiplicity p S"
    using transport
    by (simp only: prime_elem_multiplicity_mult_distrib[OF hp scalar_nz power_nz]
      prime_elem_multiplicity_power_distrib[OF hp hS] multiplicity_C_ne_zero[OF hc]
      add_0)
  show ?thesis by (simp only: equal) simp
qed

section \<open>Bivariate Ratio\<close>

instance fract :: ("{idom,ring_char_0}") field_char_0
  by standard (rule injI; simp add: of_nat_fract eq_fract)

lemma joseph_to_fract_of_nat:
  "to_fract (of_nat n::complex poly)=(of_nat n::complex poly fract)"
  by (induction n) (simp_all add: of_nat_Suc)

lemma joseph_fract_poly_pderiv:
  "pderiv (fract_poly (F::complex bivariate))=fract_poly (pderiv F)"
  by (rule poly_eqI)
    (simp add: coeff_pderiv coeff_map_poly joseph_to_fract_of_nat)

lemma y_cross_derivative_scalar_over_fraction_ring:
  fixes F G :: "complex bivariate"
  assumes hG: "G\<noteq>0" and hy: "G*biv_dy F=F*biv_dy G"
  shows "\<exists>c::complex poly fract. fract_poly F=[:c:]*fract_poly G"
proof -
  have gnz: "fract_poly G\<noteq>0" using hG by simp
  have wr: "polynomial_wronskian (fract_poly F) (fract_poly G)=0"
  proof -
    have "fract_poly G*pderiv (fract_poly F)=fract_poly F*pderiv (fract_poly G)"
      using arg_cong[OF hy, of "map_poly to_fract"]
      by (simp add: biv_dy_def joseph_fract_poly_pderiv)
    then show ?thesis by (simp add: polynomial_wronskian_def algebra_simps)
  qed
  show ?thesis by (rule polynomial_wronskian_zero_scalar_ratio[OF gnz wr])
qed

lemma bivariate_y_ratio_polynomial_relation:
  fixes F G :: "complex bivariate"
  assumes hG: "G\<noteq>0" and hy: "G*biv_dy F=F*biv_dy G"
  shows "\<exists>U V::complex poly. V\<noteq>0 \<and> [:V:]*F=[:U:]*G"
proof -
  obtain c :: "complex poly fract" where hc: "fract_poly F=[:c:]*fract_poly G"
    using y_cross_derivative_scalar_over_fraction_ring[OF hG hy] by blast
  let ?V = "lead_coeff G"
  let ?U = "coeff F (degree G)"
  have vnz: "?V\<noteq>0" using hG by simp
  have coefficient: "to_fract ?U=c*to_fract ?V"
    using arg_cong[OF hc, of "\<lambda>p. coeff p (degree G)"]
    by (simp add: coeff_map_poly)
  have "fract_poly ([:?V:]*F)=fract_poly ([:?U:]*G)"
  proof -
    have "fract_poly ([:?V:]*F)=[:to_fract ?V:]*([:c:]*fract_poly G)"
      by (simp only: fract_poly_mult hc) (simp add: map_poly_pCons)
    also have "...=[:c*to_fract ?V:]*fract_poly G"
      by (simp add: algebra_simps)
    also have "...=fract_poly ([:?U:]*G)"
      by (simp add: coefficient map_poly_pCons)
    finally show ?thesis .
  qed
  then have rel: "[:?V:]*F=[:?U:]*G" by (simp only: fract_poly_eq_iff)
  show ?thesis using vnz rel by blast
qed

lemma cleared_ratio_derivative_identity:
  fixes F G S T :: "complex bivariate"
  assumes hG: "G\<noteq>0" and hrel: "T*F=S*G"
    and hx: "G*biv_dx F=F*biv_dx G"
  shows "T*biv_dx S=S*biv_dx T"
proof -
  have hder: "biv_dx T*F+T*biv_dx F=biv_dx S*G+S*biv_dx G"
    using arg_cong[OF hrel, of biv_dx] by (simp only: biv_dx_mult)
  have hz: "(biv_dx T*F-biv_dx S*G)*G=0"
    using hder hx hrel by algebra
  have hd: "biv_dx T*F=biv_dx S*G" using hz hG by simp
  have last: "(T*biv_dx S-S*biv_dx T)*G=0"
    using hd hrel by algebra
  show ?thesis using last hG by simp
qed

lemma bivariate_cross_derivatives_constant:
  fixes F G :: "complex bivariate"
  assumes hG: "G\<noteq>0"
    and hx: "G*biv_dx F=F*biv_dx G"
    and hy: "G*biv_dy F=F*biv_dy G"
  shows "\<exists>c::complex. F=[:[:c:]:]*G"
proof -
  obtain U V :: "complex poly" where vnz: "V\<noteq>0" and rel: "[:V:]*F=[:U:]*G"
    using bivariate_y_ratio_polynomial_relation[OF hG hy] by blast
  have der: "[:V:]*biv_dx [:U:]=[:U:]*biv_dx [:V:]"
    by (rule cleared_ratio_derivative_identity[OF hG rel hx])
  have inner: "V*pderiv U=U*pderiv V"
    using der by (simp add: biv_dx_def map_poly_pCons algebra_simps)
  have inner_swapped: "U*pderiv V=pderiv U*V" using inner by algebra
  have wr: "polynomial_wronskian U V=0"
    by (simp only: polynomial_wronskian_def inner_swapped diff_self)
  obtain c where scalar: "U=[:c:]*V"
    using polynomial_wronskian_zero_scalar_ratio[OF vnz wr] by blast
  have scalar_outer: "[:U:]=[:[:c:]:]*[:V:]" using scalar by simp
  have factor: "[:V:]*F=[:V:] * ([:[:c:]:]*G)"
    using rel scalar_outer by algebra
  have outer_nz: "([:V:]::complex bivariate)\<noteq>0" using vnz by simp
  have "F=[:[:c:]:]*G" using factor
    by (simp only: mult_left_cancel[OF outer_nz])
  then show ?thesis by blast
qed

section \<open>Common Power Root\<close>

lemma reduced_multiplicity_ratio:
 fixes B R p::"complex bivariate"
 assumes B: "B\<noteq>0" and R: "R\<noteq>0" and c: "c\<noteq>0"
 and power: "B^m=[:[:c:]:]*R^omega"
 and prime: "prime_elem p" and m: "0<m"
 and ratio: "omega*d=m*n"
 shows "n*multiplicity p R=d*multiplicity p B"
proof -
 have original: "m*multiplicity p B=omega*multiplicity p R"
   by (rule multiplicity_power_ratio[OF B R c power prime])
 have "m*(n*multiplicity p R)=m*(d*multiplicity p B)"
 proof -
   have "m*(n*multiplicity p R)=(m*n)*multiplicity p R" by (simp add: mult.assoc)
   also have "...=(omega*d)*multiplicity p R" by (simp only: ratio)
   also have "...=d*(omega*multiplicity p R)" by (simp add: mult_ac)
   also have "...=d*(m*multiplicity p B)" by (simp only: original[symmetric])
   also have "...=m*(d*multiplicity p B)" by (simp add: mult_ac)
   finally show ?thesis .
 qed
 then show ?thesis using m by simp
qed

lemma reduced_multiplicity_divides:
 fixes B R p::"complex bivariate"
 assumes B: "B\<noteq>0" and R: "R\<noteq>0" and c: "c\<noteq>0"
 and power: "B^m=[:[:c:]:]*R^omega"
 and prime: "prime_elem p" and m: "0<m"
 and ratio: "omega*d=m*n" and cop: "coprime d n"
 shows "d dvd multiplicity p R"
proof -
 have eq: "n*multiplicity p R=d*multiplicity p B"
   by (rule reduced_multiplicity_ratio[OF B R c power prime m ratio])
 have "d dvd multiplicity p R*n" using eq by (simp add: mult.commute)
 then show ?thesis using cop by (simp add: coprime_dvd_mult_left_iff)
qed

lemma bivariate_unit_is_scalar:
 fixes U::"complex bivariate"
 assumes "is_unit U"
 obtains c where "c\<noteq>0" "U=[:[:c:]:]"
 using assms that
 by (auto simp: is_unit_poly_iff dvd_field_iff simp del: Missing_Polynomial.is_unit_field_poly)

lemma native_scalar_of_equal_normalizations:
 fixes B T::"complex bivariate"
 assumes B: "B\<noteq>0" and T: "T\<noteq>0" and equal: "normalize B=normalize T"
 shows "\<exists>nu::complex. nu\<noteq>0 \<and> B=[:[:nu:]:]*T"
proof -
 obtain b where b: "b\<noteq>0" "unit_factor B=[:[:b:]:]"
   by (rule bivariate_unit_is_scalar[where U="unit_factor B"]) (use B in auto)
 obtain t where t: "t\<noteq>0" "unit_factor T=[:[:t:]:]"
   by (rule bivariate_unit_is_scalar[where U="unit_factor T"]) (use T in auto)
 have Bs: "B=[:[:b:]:]*normalize T"
 proof -
   have "B=unit_factor B*normalize B" by simp
   then show ?thesis by (simp only: b(2) equal)
 qed
 have Ts: "T=[:[:t:]:]*normalize T"
 proof -
   have "T=unit_factor T*normalize T" by simp
   then show ?thesis by (simp only: t(2))
 qed
 have scalar: "([:[:b/t:]:]::complex bivariate)*[:[:t:]:]=[:[:b:]:]"
   using t by simp
 have shape: "B=[:[:b/t:]:]*T"
 proof -
   have "B=[:[:b:]:]*normalize T" by (rule Bs)
   also have "...=[:[:b/t:]:]*([:[:t:]:]*normalize T)"
     by (simp only: mult.assoc[symmetric] scalar)
   also have "...=[:[:b/t:]:]*T"
     by (rule arg_cong[OF Ts[symmetric]])
   finally show ?thesis .
 qed
 show ?thesis by (intro exI[of _ "b/t"]) (use b t shape in auto)
qed


lemma native_normalized_prime_product:
 fixes R::"complex bivariate"
 assumes R: "R\<noteq>0"
 shows "normalize(\<Prod>p\<in>prime_factors R. p^multiplicity p R)=normalize R"
proof -
 have factors: "(\<Prod>p\<in>prime_factors R. p^multiplicity p R)=prod_mset(prime_factorization R)"
 proof -
   have "prod_mset(prime_factorization R)=
     (\<Prod>p\<in>prime_factors R. p^count(prime_factorization R) p)"
     by (subst prod_mset_multiplicity) simp_all
   also have "...=(\<Prod>p\<in>prime_factors R. p^multiplicity p R)"
   proof (rule prod.cong)
     show "prime_factors R=prime_factors R" by simp
     fix p assume p: "p\<in>prime_factors R"
     have prime: "prime p" by (rule in_prime_factors_imp_prime[OF p])
     show "p^count(prime_factorization R) p=p^multiplicity p R"
       by (simp only: count_prime_factorization_prime[OF prime])
   qed
   finally show ?thesis by simp
 qed
 show ?thesis by (simp only: factors prod_mset_prime_factorization_weak[OF R])
qed

lemma bivariate_common_root_of_coprime_ratio:
 fixes B R::"complex bivariate"
 assumes B: "B\<noteq>0" and R: "R\<noteq>0" and c: "c\<noteq>0"
 and ratio: "omega*d=m*n" and m: "0<m" and omega: "0<omega"
 and n: "0<n" and d: "0<d" and cop: "coprime d n"
 and power: "B^m=[:[:c:]:]*R^omega"
 shows "\<exists>S nu mu. S\<noteq>0 \<and> nu\<noteq>0 \<and> mu\<noteq>0 \<and>
   R=[:[:nu:]:]*S^d \<and> B=[:[:mu:]:]*S^n"
proof -
 let ?A="prime_factors R"
 let ?S="\<Prod>p\<in>?A. p^(multiplicity p R div d)"
 have multiplicities: "n*multiplicity p R=d*multiplicity p B" if "prime p" for p
   by (rule reduced_multiplicity_ratio[OF B R c power prime_imp_prime_elem[OF that] m ratio])
 have divisible: "d dvd multiplicity p R" if "prime p" for p
   by (rule reduced_multiplicity_divides[OF B R c power prime_imp_prime_elem[OF that] m ratio cop])
 have factors: "prime_factors B=?A"
   unfolding prime_factors_multiplicity
 proof (rule Collect_cong)
   fix p
   show "(prime p \<and> 0<multiplicity p B)=(prime p \<and> 0<multiplicity p R)"
   proof (cases "prime p")
     case True
     have eq: "n*multiplicity p R=d*multiplicity p B" by (rule multiplicities[OF True])
     have zero_eq: "(multiplicity p R=0)=(multiplicity p B=0)"
     proof -
       have "(n*multiplicity p R=0)=(d*multiplicity p B=0)" by (simp only: eq)
       then show ?thesis using n d by simp
     qed
     show ?thesis using True zero_eq
       by (cases "multiplicity p R=0"; cases "multiplicity p B=0") auto
   next
     case False then show ?thesis by simp
   qed
 qed
 have exponents_d: "(multiplicity p R div d)*d=multiplicity p R" if "p\<in>?A" for p
   using divisible[OF in_prime_factors_imp_prime[OF that]] by simp
 have exponents_n: "(multiplicity p R div d)*n=multiplicity p B" if "p\<in>?A" for p
 proof -
   have eq: "n*multiplicity p R=d*multiplicity p B"
     by (rule multiplicities[OF in_prime_factors_imp_prime[OF that]])
   have "d*((multiplicity p R div d)*n)=n*((multiplicity p R div d)*d)" by (simp only: mult_ac)
   also have "...=n*multiplicity p R" by (simp only: exponents_d[OF that])
   also have "...=d*multiplicity p B" by (rule eq)
   finally have products: "d*((multiplicity p R div d)*n)=d*multiplicity p B" .
   have dne: "d\<noteq>0" using d by arith
   show ?thesis using products by (simp only: mult_left_cancel[OF dne])
 qed
 have root_d: "normalize(?S^d)=normalize R"
 proof -
   have "?S^d=(\<Prod>p\<in>?A. p^multiplicity p R)"
     by (simp only: prod_power_distrib power_mult[symmetric])
       (rule prod.cong, simp, simp add: exponents_d)
   then show ?thesis by (simp only: native_normalized_prime_product[OF R])
 qed
 have root_n: "normalize(?S^n)=normalize B"
 proof -
   have "?S^n=(\<Prod>p\<in>?A. p^multiplicity p B)"
     by (simp only: prod_power_distrib power_mult[symmetric])
       (rule prod.cong, simp, simp add: exponents_n)
   then show ?thesis using native_normalized_prime_product[OF B] factors by simp
 qed
 have Sne: "?S\<noteq>0" using root_d R d by auto
 have Sd: "?S^d\<noteq>0" and Sn: "?S^n\<noteq>0" using Sne by simp_all
 obtain nu where nu: "nu\<noteq>0" and Rshape: "R=[:[:nu:]:]*?S^d"
   using native_scalar_of_equal_normalizations[OF R Sd root_d[symmetric]] by auto
 obtain mu where mu: "mu\<noteq>0" and Bshape: "B=[:[:mu:]:]*?S^n"
   using native_scalar_of_equal_normalizations[OF B Sn root_n[symmetric]] by auto
 show ?thesis
   by (intro exI[of _ ?S] exI[of _ nu] exI[of _ mu] conjI;
       fact Sne nu mu Rshape Bshape)
qed

definition PrimitiveFactorProfile::"complex bivariate\<Rightarrow>bool" where
 "PrimitiveFactorProfile R \<longleftrightarrow> (\<forall>d::nat. 1<d \<longrightarrow> (\<exists>p. prime_elem p \<and> \<not>d dvd multiplicity p R))"

lemma native_scalar_power_of_multiplicity_divisibility:
 fixes R::"complex bivariate"
 assumes R: "R\<noteq>0"
 and divides: "\<And>p. prime_elem p \<Longrightarrow> d dvd multiplicity p R"
 shows "\<exists>nu S. nu\<noteq>0 \<and> R=[:[:nu:]:]*S^d"
proof -
 let ?S="\<Prod>p\<in>prime_factors R. p^(multiplicity p R div d)"
 have exponent: "(multiplicity p R div d)*d=multiplicity p R" if "p\<in>prime_factors R" for p
   using divides[OF prime_imp_prime_elem[OF in_prime_factors_imp_prime[OF that]]] by simp
 have root: "normalize(?S^d)=normalize R"
 proof -
   have "?S^d=(\<Prod>p\<in>prime_factors R. p^multiplicity p R)"
     by (simp only: prod_power_distrib power_mult[symmetric])
       (rule prod.cong, simp, simp add: exponent)
   then show ?thesis by (simp only: native_normalized_prime_product[OF R])
 qed
 have power_ne: "?S^d\<noteq>0" using root R by auto
 obtain nu where nu: "nu\<noteq>0" and shape: "R=[:[:nu:]:]*?S^d"
   using native_scalar_of_equal_normalizations[OF R power_ne root[symmetric]] by auto
 show ?thesis by (intro exI[of _ nu] exI[of _ ?S]) (use nu shape in blast)
qed

lemma primitive_factor_profile_of_no_proper_power:
 fixes R::"complex bivariate"
 assumes R: "R\<noteq>0"
 and no_power: "\<And>d S mu. 1<d \<Longrightarrow> mu\<noteq>0 \<Longrightarrow> R\<noteq>[:[:mu:]:]*S^d"
 shows "PrimitiveFactorProfile R"
 unfolding PrimitiveFactorProfile_def
proof (intro allI impI)
 fix d::nat assume d: "1<d"
 show "\<exists>p. prime_elem p \<and> \<not>d dvd multiplicity p R"
 proof (rule ccontr)
   assume absent: "\<not>(\<exists>p. prime_elem p \<and> \<not>d dvd multiplicity p R)"
   have divides: "d dvd multiplicity p R" if "prime_elem p" for p using absent that by blast
   obtain mu S where mu: "mu\<noteq>0" and shape: "R=[:[:mu:]:]*S^d"
     using native_scalar_power_of_multiplicity_divisibility[OF R divides] by auto
   show False using no_power[OF d mu] shape by contradiction
 qed
qed

lemma primitive_factor_profile_iff_no_proper_power:
 fixes R::"complex bivariate"
 assumes R: "R\<noteq>0"
 shows "PrimitiveFactorProfile R \<longleftrightarrow>
 (\<forall>d::nat. 1<d \<longrightarrow> (\<forall>S mu. mu\<noteq>0 \<longrightarrow> R\<noteq>[:[:mu:]:]*S^d))"
proof
 assume profile: "PrimitiveFactorProfile R"
 show "\<forall>d::nat. 1<d \<longrightarrow> (\<forall>S mu. mu\<noteq>0 \<longrightarrow> R\<noteq>[:[:mu:]:]*S^d)"
 proof (intro allI impI notI)
   fix d S mu assume d: "1<d" and mu: "mu\<noteq>0" and shape: "R=[:[:mu:]:]*S^d"
   obtain p where prime: "prime_elem p" and not_divides: "\<not>d dvd multiplicity p R"
     using profile d unfolding PrimitiveFactorProfile_def by blast
   show False using multiplicity_dvd_of_scalar_proper_power[OF R d mu shape prime] not_divides
     by contradiction
 qed
next
 assume no_power: "\<forall>d::nat. 1<d \<longrightarrow> (\<forall>S mu. mu\<noteq>0 \<longrightarrow> R\<noteq>[:[:mu:]:]*S^d)"
 show "PrimitiveFactorProfile R"
   by (rule primitive_factor_profile_of_no_proper_power[OF R]) (use no_power in blast)
qed

lemma exponent_divides_of_primitive_factor_profile:
 fixes B R::"complex bivariate"
 assumes m: "0<m" and B: "B\<noteq>0" and R: "R\<noteq>0" and c: "c\<noteq>0"
 and power: "B^m=[:[:c:]:]*R^omega" and profile: "PrimitiveFactorProfile R"
 shows "m dvd omega"
proof -
 let ?g="gcd m omega" let ?a="m div ?g" let ?b="omega div ?g"
 have g: "0<?g" using m by simp
 have ma: "?g*?a=m" by (simp add: dvd_mult_div_cancel gcd_dvd1)
 have ob: "?g*?b=omega" by (simp add: dvd_mult_div_cancel gcd_dvd2)
 have a: "0<?a" using ma m by (cases "?a=0") auto
 have cop: "coprime ?a ?b" by (rule div_gcd_coprime) (use m in auto)
 have ratio: "omega*?a=m*?b"
 proof -
   have "?g*(omega*?a)=omega*(?g*?a)" by (simp add: mult_ac)
   also have "...=omega*m" by (simp only: ma)
   also have "...=m*(?g*?b)" by (simp only: ob; simp add: mult.commute)
   also have "...=?g*(m*?b)" by (simp add: mult_ac)
   finally have products: "?g*(omega*?a)=?g*(m*?b)" .
   have gne: "?g\<noteq>0" using g by arith
   show ?thesis using products by (simp only: mult_left_cancel[OF gne])
 qed
 have small: "\<not>1<?a"
 proof
   assume proper: "1<?a"
   obtain p where prime: "prime_elem p" and not_divides: "\<not>?a dvd multiplicity p R"
     using profile proper unfolding PrimitiveFactorProfile_def by blast
   have "?a dvd multiplicity p R"
     by (rule reduced_multiplicity_divides[OF B R c power prime m ratio cop])
   then show False using not_divides by contradiction
 qed
 have one: "?a=1" using a small by arith
 have "m=?g" using ma by (simp add: one)
 then show ?thesis using gcd_dvd2[of m omega] by simp
qed


lemma scalar_power_of_divisible_exponents:
 fixes B R::"complex bivariate"
 assumes m: "0<m" and c: "c\<noteq>0" and power: "B^m=[:[:c:]:]*R^omega"
 and divides: "m dvd omega"
 shows "\<exists>nu::complex. \<exists>k::nat. nu\<noteq>0 \<and> omega=m*k \<and> B=[:[:nu:]:]*R^k"
proof -
 obtain k where k: "omega=m*k" using divides by (auto simp: dvd_def)
 have reordered: "R^omega=(R^k)^m" by (simp only: k mult.commute[of m k] power_mult)
 have powers: "B^m=[:[:c:]:]*(R^k)^m" using power by (simp only: reordered)
 show ?thesis
 proof (cases "B=0")
   case True
   have Bpower: "B^m=0" using True m by (cases m) auto
   have scalar_ne: "([:[:c:]:]::complex bivariate)\<noteq>0" using c by simp
   have zero_product: "[:[:c:]:]*(R^k)^m=0" using powers Bpower by simp
   have zero_power: "(R^k)^m=0" using zero_product scalar_ne by (simp only: mult_eq_0_iff; blast)
   have Tzero: "R^k=0" using zero_power by (simp only: power_eq_0_iff; blast)
   show ?thesis by (intro exI[of _ "1::complex"] exI[of _ k]) (simp add: True Tzero k)
 next
   case False
   have T: "R^k\<noteq>0"
   proof
     assume zero: "R^k=0"
     have term_power_zero: "(R^k)^m=0" using zero m by (cases m) auto
     have Bpower: "B^m=0" using powers term_power_zero by simp
     have Bzero: "B=0" using Bpower by (simp only: power_eq_0_iff; blast)
     show False using False Bzero by contradiction
   qed
   have normalized: "normalize B=normalize(R^k)"
   proof (rule multiplicity_eq_imp_eq[where x=B and y="R^k", OF False T])
     fix p::"complex bivariate" assume prime: "prime p"
     have equality: "m*multiplicity p B=m*multiplicity p (R^k)"
       by (rule multiplicity_power_ratio[OF False T c powers prime_imp_prime_elem[OF prime]])
     show "multiplicity p B=multiplicity p (R^k)" using equality m by simp
   qed
   obtain nu where nu: "nu\<noteq>0" and shape: "B=[:[:nu:]:]*R^k"
     using native_scalar_of_equal_normalizations[OF False T normalized] by auto
   show ?thesis by (intro exI[of _ nu] exI[of _ k]) (use nu shape k in blast)
 qed
qed

lemma scalar_power_of_primitive_factor_profile:
 fixes B R::"complex bivariate"
 assumes m: "0<m" and B: "B\<noteq>0" and R: "R\<noteq>0" and c: "c\<noteq>0"
 and power: "B^m=[:[:c:]:]*R^omega" and profile: "PrimitiveFactorProfile R"
 shows "\<exists>nu::complex. \<exists>k::nat. nu\<noteq>0 \<and> omega=m*k \<and> B=[:[:nu:]:]*R^k"
 by (rule scalar_power_of_divisible_exponents[OF m c power exponent_divides_of_primitive_factor_profile[OF m B R c power profile]])

lemma scalar_power_of_no_proper_power:
 fixes B R::"complex bivariate"
 assumes m: "0<m" and B: "B\<noteq>0" and R: "R\<noteq>0" and c: "c\<noteq>0"
 and power: "B^m=[:[:c:]:]*R^omega"
 and no_power: "\<And>d S mu. 1<d \<Longrightarrow> mu\<noteq>0 \<Longrightarrow> R\<noteq>[:[:mu:]:]*S^d"
 shows "\<exists>nu::complex. \<exists>k::nat. nu\<noteq>0 \<and> omega=m*k \<and> B=[:[:nu:]:]*R^k"
 by (rule scalar_power_of_primitive_factor_profile[OF m B R c power primitive_factor_profile_of_no_proper_power[OF R no_power]])

section \<open>Univariate Two Bracket Factors\<close>

lemma polynomial_power_derivative_cleared:
 fixes u::"complex poly"
 shows "u*pderiv(u^a)=of_nat a*u^a*pderiv u"
proof(cases a)
 case 0 then show ?thesis by simp
next
 case(Suc k)
 have derivative: "pderiv(u^Suc k)=of_nat(Suc k)*u^k*pderiv u"
   by (subst pderiv_power_Suc)
      (simp only: of_nat_poly mult_pCons_left mult_zero_left pCons_0_0 add_0; simp)
 show ?thesis by(simp only: Suc derivative) (simp add: power_Suc algebra_simps)
qed

lemma polynomial_cleared_factor_derivative_identity:
  fixes u F G :: "complex poly"
  shows "u*([:of_int m:]*(u^a*F)*pderiv (u^b*G)-
      [:of_int n:]*(u^b*G)*pderiv (u^a*F)) =
    u^(a+b)*([:of_int m*of_nat b-of_int n*of_nat a:]*F*G*pderiv u +
      u*([:of_int m:]*F*pderiv G-[:of_int n:]*G*pderiv F))"
proof -
  note ha = polynomial_power_derivative_cleared[where u=u and a=a]
  note hb = polynomial_power_derivative_cleared[where u=u and a=b]
  have deriv_mult: "pderiv (p*q)=pderiv p*q+p*pderiv q" for p q
    by (simp add: pderiv_mult algebra_simps)
  have scalar: "([:of_int m*of_nat b-of_int n*of_nat a:]::complex poly)=
      [:of_int m:]*of_nat b-[:of_int n:]*of_nat a"
    by (simp add: of_nat_poly)
  have "u*([:of_int m:]*(u^a*F)*pderiv (u^b*G)-
      [:of_int n:]*(u^b*G)*pderiv (u^a*F)) =
      [:of_int m:]*u^a*F*G*(u*pderiv (u^b))-
      [:of_int n:]*u^b*G*F*(u*pderiv (u^a))+
      u*([:of_int m:]*u^a*F*u^b*pderiv G-
        [:of_int n:]*u^b*G*u^a*pderiv F)"
    by (simp only: deriv_mult) (simp add: algebra_simps)
  also have "... = u^(a+b)*
      (([:of_int m:]*of_nat b-[:of_int n:]*of_nat a)*F*G*pderiv u+
      u*([:of_int m:]*F*pderiv G-[:of_int n:]*G*pderiv F))"
    by (simp only: ha hb power_add) (simp add: algebra_simps)
  also have "... = u^(a+b)*
      ([:of_int m*of_nat b-of_int n*of_nat a:]*F*G*pderiv u+
      u*([:of_int m:]*F*pderiv G-[:of_int n:]*G*pderiv F))"
    by (simp only: scalar)
  finally show ?thesis .
qed

lemma polynomial_high_bracket_factor_resonance:
  fixes u F G h t :: "complex poly"
  assumes hu: "prime_elem u"
    and hF: "\<not>u dvd F" and hG: "\<not>u dvd G"
    and hdu: "\<not>u dvd pderiv u"
    and hhigh: "u^(a+b) dvd h"
    and he: "[:of_int m:]*(u^a*F)*pderiv (u^b*G)-
      [:of_int n:]*(u^b*G)*pderiv (u^a*F)=t*h"
  shows "m*int b=n*int a"
proof -
  obtain H where hH: "h=u^(a+b)*H" using hhigh by (auto simp: dvd_def)
  let ?c = "(of_int m::complex)*of_nat b-of_int n*of_nat a"
  let ?C = "([:?c:]::complex poly)"
  let ?K = "[:of_int m:]*F*pderiv G-[:of_int n:]*G*pderiv F"
  have nz: "u^(a+b)\<noteq>0" using hu by (simp add: prime_elem_def)
  have factor: "u^(a+b)*(?C*F*G*pderiv u+u*?K)=u^(a+b)*(u*t*H)"
  proof -
    have "u^(a+b)*(?C*F*G*pderiv u+u*?K)=
        u*([:of_int m:]*(u^a*F)*pderiv (u^b*G)-
          [:of_int n:]*(u^b*G)*pderiv (u^a*F))"
      by (rule polynomial_cleared_factor_derivative_identity[symmetric])
    also have "...=u*(t*h)" by (simp only: he)
    also have "...=u^(a+b)*(u*t*H)" by (simp only: hH) (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have hc: "?C*F*G*pderiv u+u*?K=u*t*H"
    using factor by (simp only: mult_left_cancel[OF nz])
  have hd: "u dvd ?C*F*G*pderiv u"
  proof -
    have "?C*F*G*pderiv u=u*t*H-u*?K" using hc by (simp only: eq_diff_eq)
    also have "...=u*(t*H-?K)" by (simp add: algebra_simps)
    finally have "?C*F*G*pderiv u=u*(t*H-?K)" .
    then show ?thesis by (auto simp: dvd_def)
  qed
  have hcc: "u dvd ?C"
    using hd hF hG hdu by (simp only: prime_elem_dvd_mult_iff[OF hu]) blast
  have czero: "?c=0"
  proof (rule ccontr)
    assume "?c\<noteq>0"
    then have unit: "?C*[:inverse ?c:]=1" by (simp add: one_pCons)
    have "?C dvd 1" unfolding dvd_def
      by (rule exI[of _ "[:inverse ?c:]"]) (rule sym[OF unit])
    then have "u dvd 1" by (rule dvd_trans[OF hcc])
    then show False using prime_elem_not_unit[OF hu] by contradiction
  qed
  have cast: "(of_int (m*int b)::complex)=of_int (n*int a)"
    using czero by simp
  show ?thesis using cast by (simp only: of_int_eq_iff)
qed

section \<open>Homogeneous Power Ratio\<close>

lemma homogeneous_poisson_derivative_identities:
  fixes B R :: "complex bivariate"
  assumes hB: "weighted_homogeneous rho sigma omega B"
    and hR: "weighted_homogeneous rho sigma m R"
    and hbr: "biv_poisson B R=0"
  shows "([:[:of_int m:]:]*(R*biv_dx B)=[:[:of_int omega:]:]*(B*biv_dx R)) \<and>
    ([:[:of_int m:]:]*(R*biv_dy B)=[:[:of_int omega:]:]*(B*biv_dy R))"
  using homogeneous_poisson_euler_bracket_identities[OF hB hR] hbr
  by (simp add: algebra_simps)

lemma joseph_cross_derivative_of_logarithmic_identity:
  fixes B R :: "complex bivariate"
  assumes h: "of_nat (Suc a)*(R*biv_deriv is_y B)=of_nat (Suc b)*(B*biv_deriv is_y R)"
  shows "R^Suc b*biv_deriv is_y (B^Suc a)=B^Suc a*biv_deriv is_y (R^Suc b)"
proof -
  have dpow: "biv_deriv is_y (T^Suc n)=of_nat (Suc n)*T^n*biv_deriv is_y T" for T n
    by (cases is_y)
       (simp_all only: biv_deriv_def if_True if_False biv_dx_power_Suc biv_dy_power_Suc)
  show ?thesis
  proof -
    have left: "R^Suc b*biv_deriv is_y (B^Suc a)=
        B^a*R^b*(of_nat (Suc a)*(R*biv_deriv is_y B))"
      by (simp only: dpow) (simp only: power_Suc; algebra)
    have right: "B^Suc a*biv_deriv is_y (R^Suc b)=
        B^a*R^b*(of_nat (Suc b)*(B*biv_deriv is_y R))"
      by (simp only: dpow) (simp only: power_Suc; algebra)
    show ?thesis by (simp only: left right h)
  qed
qed

lemma power_cross_derivative_identities:
  fixes B R :: "complex bivariate"
  assumes hm: "0<m" and ho: "0<omega"
    and hx: "of_nat m*(R*biv_dx B)=of_nat omega*(B*biv_dx R)"
    and hy: "of_nat m*(R*biv_dy B)=of_nat omega*(B*biv_dy R)"
  shows "(R^omega*biv_dx (B^m)=B^m*biv_dx (R^omega)) \<and>
    (R^omega*biv_dy (B^m)=B^m*biv_dy (R^omega))"
proof -
  obtain a where ma: "m=Suc a" using hm by (cases m) auto
  obtain b where ob: "omega=Suc b" using ho by (cases omega) auto
  have dx: "of_nat (Suc a)*(R*biv_deriv False B)=of_nat (Suc b)*(B*biv_deriv False R)"
    using hx by (simp add: ma ob biv_deriv_def)
  have dy: "of_nat (Suc a)*(R*biv_deriv True B)=of_nat (Suc b)*(B*biv_deriv True R)"
    using hy by (simp add: ma ob biv_deriv_def)
  show ?thesis
    using joseph_cross_derivative_of_logarithmic_identity[OF dx]
      joseph_cross_derivative_of_logarithmic_identity[OF dy]
    by (simp add: ma ob biv_deriv_def)
qed

lemma homogeneous_poisson_power_ratio:
  fixes B R :: "complex bivariate"
  assumes hm: "0<m" and ho: "0<omega"
    and hB0: "B\<noteq>0" and hR0: "R\<noteq>0"
    and hB: "weighted_homogeneous rho sigma (int omega) B"
    and hR: "weighted_homogeneous rho sigma (int m) R"
    and hbr: "biv_poisson B R=0"
  shows "\<exists>c::complex. c\<noteq>0 \<and> B^m=[:[:c:]:]*R^omega"
proof -
  note der = homogeneous_poisson_derivative_identities[OF hB hR hbr]
  have dx: "of_nat m*(R*biv_dx B)=of_nat omega*(B*biv_dx R)"
    and dy: "of_nat m*(R*biv_dy B)=of_nat omega*(B*biv_dy R)"
    using der by (simp_all add: of_nat_poly)
  note cross = power_cross_derivative_identities[OF hm ho dx dy]
  have rnz: "R^omega\<noteq>0" using hR0 by simp
  obtain c where scalar: "B^m=[:[:c:]:]*R^omega"
    using bivariate_cross_derivatives_constant[OF rnz cross[THEN conjunct1] cross[THEN conjunct2]]
    by blast
  have cnz: "c\<noteq>0" using scalar hB0 by auto
  show ?thesis using scalar cnz by blast
qed

section \<open>Mate Power Arithmetic\<close>

text \<open>For a nonzero univariate polynomial, native order at zero is
exactly the source natTrailingDegree. The source assumptions on nonzero
polynomials supply nontriviality; the native ring is an integral domain.\<close>

lemma natTrailingDegree_pow_of_ne_zero:
 fixes f::"'a::idom poly"
 assumes f: "f\<noteq>0"
 shows "order 0 (f^n)=n*order 0 f"
proof (induction n)
 case 0
 show ?case by simp
next
 case (Suc n)
 have product: "f^n*f\<noteq>0" using f by simp
 have "order 0 (f^Suc n)=order 0 (f^n)+order 0 f"
   by (simp only: power_Suc2 order_mult[OF product])
 then show ?case by (simp only: Suc.IH) (simp add: algebra_simps)
qed

lemma natTrailingDegree_X_pow_mul_of_coeff_zero_ne_zero:
 fixes g::"'a::idom poly"
 assumes constant_fact: "coeff g 0\<noteq>0"
 shows "order 0 ([:0,1:]^n*g)=n"
proof -
 have g: "g\<noteq>0" using constant_fact by auto
 have evaluated: "poly g 0\<noteq>0" using constant_fact by (simp only: poly_0_coeff_0; simp)
 have zero: "order 0 g=0" by (rule order_0I[OF evaluated])
 have product: "[:0,1:]^n*g\<noteq>0" using g by simp
 have Xorder: "order 0 ([:0,1:]^n)=n" using order_power_n_n[of 0 n] by simp
 show ?thesis by (simp only: order_mult[OF product] Xorder zero add_0)
qed

lemma power_ratio_lowest_order_divides:
 fixes f g::"'a::idom poly"
 assumes f: "f\<noteq>0" and c: "c\<noteq>0"
 and degree: "order 0 g=omega"
 and power: "f^rho=[:c:]*g"
 shows "rho dvd omega"
proof -
 have scalar: "[:c:]*g=smult c g" by simp
 have equality: "order 0 (f^rho)=order 0 ([:c:]*g)" by (rule arg_cong[OF power])
 have product: "rho*order 0 f=omega"
   using equality by (simp only: natTrailingDegree_pow_of_ne_zero[OF f]
     scalar order_smult[OF c] degree)
 show ?thesis by (rule dvdI[of _ _ "order 0 f"]) (rule sym[OF product])
qed

lemma cross_derivative_of_equal_powers:
 fixes F G::"complex bivariate"
 assumes positive: "0<n" and F: "F\<noteq>0"
 and power: "F^n=[:[:c:]:]*G^n"
 shows "G*biv_deriv is_y F=F*biv_deriv is_y G"
proof -
 obtain k where n: "n=Suc k" using positive by (cases n) auto
 let ?C="[:[:c:]:]::complex bivariate"
 have derivative_power: "biv_deriv is_y (T^Suc k)= of_nat(Suc k)*T^k*biv_deriv is_y T" for T
   by (cases is_y) (simp_all only: biv_deriv_def if_True if_False biv_dx_power_Suc biv_dy_power_Suc)
 have constant_fact: "biv_deriv is_y ?C=0"
   by (cases is_y) (simp_all add: biv_deriv_def biv_dx_def biv_dy_def map_poly_pCons)
 have derivative_mult: "biv_deriv is_y (A*B)=biv_deriv is_y A*B+A*biv_deriv is_y B" for A B
   by (cases is_y) (simp_all only: biv_deriv_def if_True if_False biv_dx_mult biv_dy_mult)
 have differentiated: "of_nat(Suc k)*F^k*biv_deriv is_y F=
   ?C*(of_nat(Suc k)*G^k*biv_deriv is_y G)"
   using arg_cong[OF power, of "biv_deriv is_y"]
   by (simp only: n derivative_power derivative_mult constant_fact mult_zero_left add_0)
 have Fpower: "F*F^k=F^Suc k" by (simp add: power_Suc mult.commute)
 have Gpower: "G*G^k=G^Suc k" by (simp add: power_Suc mult.commute)
 have factor: "(of_nat(Suc k)*F^k)*(G*biv_deriv is_y F-F*biv_deriv is_y G)=0"
 proof -
   have relation: "F^Suc k=?C*G^Suc k" using power by (simp only: n)
   have transported: "(of_nat(Suc k)*F^k*biv_deriv is_y F)*G=
     (?C*(of_nat(Suc k)*G^k*biv_deriv is_y G))*G"
     by (rule arg_cong[OF differentiated, where f="\<lambda>z. z*G"])
   have same: "(of_nat(Suc k)*F^k)*(G*biv_deriv is_y F)=
     (of_nat(Suc k)*F^k)*(F*biv_deriv is_y G)"
   proof -
     have "(of_nat(Suc k)*F^k)*(G*biv_deriv is_y F)=
       (of_nat(Suc k)*F^k*biv_deriv is_y F)*G" by algebra
     also have "...=(?C*(of_nat(Suc k)*G^k*biv_deriv is_y G))*G" by (rule transported)
     also have "...= of_nat(Suc k)*(?C*(G*G^k))*biv_deriv is_y G" by algebra
     also have "...= of_nat(Suc k)*(F*F^k)*biv_deriv is_y G"
       by (simp only: Gpower relation[symmetric] Fpower)
     also have "...=(of_nat(Suc k)*F^k)*(F*biv_deriv is_y G)" by algebra
     finally show ?thesis .
   qed
   show ?thesis by (simp only: right_diff_distrib same diff_self)
 qed
 have complex_cast: "(of_nat(Suc k)::complex)\<noteq>0"
   by (simp only: of_nat_eq_0_iff; simp)
 have scalar: "(of_nat(Suc k)::complex bivariate)\<noteq>0"
   using complex_cast by (simp only: of_nat_poly pCons_eq_0_iff; blast)
 have nonzero: "(of_nat(Suc k)::complex bivariate)*F^k\<noteq>0" using scalar F by simp
 have zero: "G*biv_deriv is_y F-F*biv_deriv is_y G=0"
   using factor nonzero by (simp only: mult_eq_0_iff; blast)
 show ?thesis by (rule iffD2[OF eq_iff_diff_eq_0 zero])
qed

lemma equal_positive_powers_scalar_ratio:
 fixes F G::"complex bivariate"
 assumes positive: "0<n" and F: "F\<noteq>0" and G: "G\<noteq>0"
 and power: "F^n=[:[:c:]:]*G^n"
 shows "\<exists>nu::complex. F=[:[:nu:]:]*G"
proof -
 have dx: "G*biv_dx F=F*biv_dx G"
   using cross_derivative_of_equal_powers[where is_y=False, OF positive F power]
   by (simp only: biv_deriv_def if_False)
 have dy: "G*biv_dy F=F*biv_dy G"
   using cross_derivative_of_equal_powers[where is_y=True, OF positive F power]
   by (simp only: biv_deriv_def if_True)
 show ?thesis by (rule bivariate_cross_derivatives_constant[OF G dx dy])
qed

section \<open>Univariate Two Bracket Divisibility\<close>

lemma polynomial_prime_derivative_not_dvd:
 fixes u::"complex poly"
 assumes hu: "prime_elem u"
 shows "\<not>u dvd pderiv u"
proof
 assume divides: "u dvd pderiv u"
 have degree: "degree u=0" using divides by simp
 have constant_form: "u=[:coeff u 0:]" using degree_0_id[OF degree] by simp
 have nz: "coeff u 0\<noteq>0" using hu constant_form by(auto simp: prime_elem_def)
 have product: "u*[:inverse(coeff u 0):]=[:coeff u 0:]*[:inverse(coeff u 0):]"
   using constant_form by(rule arg_cong)
 have unit: "u*[:inverse(coeff u 0):]=1" by(rule trans[OF product]) (simp add: nz one_pCons)
 have "u dvd 1" by(rule dvdI[of _ _ "[:inverse(coeff u 0):]"]) (rule unit[symmetric])
 then show False using prime_elem_not_unit[OF hu] by contradiction
qed

lemma native_univariate_prime_power_decomposition:
 fixes f u::"complex poly"
 assumes f: "f\<noteq>0" and u: "prime_elem u"
 obtains F where "f=u^multiplicity u f*F" "\<not>u dvd F"
 by (rule multiplicity_decompose'[OF f])
   (use u that in \<open>auto simp: prime_elem_def simp del: Missing_Polynomial.is_unit_field_poly\<close>)

lemma polynomial_zero_bracket_multiplicity_ratio:
 fixes f h u::"complex poly" and m r::int
 assumes f: "f\<noteq>0" and h: "h\<noteq>0"
 and equation: "[:of_int m:]*f*pderiv h-[:of_int r:]*h*pderiv f=0"
 and u: "prime_elem u"
 shows "m*int(multiplicity u h)=r*int(multiplicity u f)"
proof -
 obtain F where F: "f=u^multiplicity u f*F" "\<not>u dvd F"
   by(rule native_univariate_prime_power_decomposition[OF f u])
 obtain H where H: "h=u^multiplicity u h*H" "\<not>u dvd H"
   by(rule native_univariate_prime_power_decomposition[OF h u])
 have derivative: "\<not>u dvd pderiv u" by(rule polynomial_prime_derivative_not_dvd[OF u])
 have high: "u^(multiplicity u f+multiplicity u h) dvd (0::complex poly)" by simp
 have expanded: "[:of_int m:]*(u^multiplicity u f*F)*pderiv(u^multiplicity u h*H)-
 [:of_int r:]*(u^multiplicity u h*H)*pderiv(u^multiplicity u f*F)=0*0"
   using equation by(simp only: F(1)[symmetric] H(1)[symmetric] mult_zero_left)
 show ?thesis by(rule polynomial_high_bracket_factor_resonance[OF u F(2) H(2) derivative high expanded])
qed

lemma polynomial_two_bracket_numerator_divisibility:
 fixes f g h t::"complex poly" and m n r delta::int
 assumes f: "f\<noteq>0" and g: "g\<noteq>0" and h: "h\<noteq>0"
 and m: "0<m" and delta: "0<delta" and weight: "r=m+n-delta"
 and first: "[:of_int m:]*f*pderiv g-[:of_int n:]*g*pderiv f=t*h"
 and second: "[:of_int m:]*f*pderiv h-[:of_int r:]*pderiv f*h=0"
 shows "h dvd f*g"
proof(rule multiplicity_le_imp_dvd[OF h])
 fix u::"complex poly" assume prime: "prime u"
 have u: "prime_elem u" using prime by(simp add: prime_def)
 have central: "[:of_int m:]*f*pderiv h-[:of_int r:]*h*pderiv f=0"
   using second by(simp add: algebra_simps)
 have count: "m*int(multiplicity u h)=r*int(multiplicity u f)"
   by(rule polynomial_zero_bracket_multiplicity_ratio[OF f h central u])
 have small: "multiplicity u h\<le>multiplicity u f+multiplicity u g"
 proof(rule ccontr)
   assume excessive: "\<not>multiplicity u h\<le>multiplicity u f+multiplicity u g"
   obtain F where F: "f=u^multiplicity u f*F" "\<not>u dvd F"
     by(rule native_univariate_prime_power_decomposition[OF f u])
   obtain G where G: "g=u^multiplicity u g*G" "\<not>u dvd G"
     by(rule native_univariate_prime_power_decomposition[OF g u])
   have high: "u^(multiplicity u f+multiplicity u g) dvd h"
     by(rule multiplicity_dvd') (use excessive in arith)
   have derivative: "\<not>u dvd pderiv u" by(rule polynomial_prime_derivative_not_dvd[OF u])
   have expanded: "[:of_int m:]*(u^multiplicity u f*F)*pderiv(u^multiplicity u g*G)-
     [:of_int n:]*(u^multiplicity u g*G)*pderiv(u^multiplicity u f*F)=t*h"
     using first by(simp only: F(1)[symmetric] G(1)[symmetric])
   have resonance: "m*int(multiplicity u g)=n*int(multiplicity u f)"
     by(rule polynomial_high_bracket_factor_resonance[OF u F(2) G(2) derivative high expanded])
   have balance: "m*(int(multiplicity u h)-int(multiplicity u f)-int(multiplicity u g))=
     -delta*int(multiplicity u f)" using count resonance weight by algebra
   have difference: "0<int(multiplicity u h)-int(multiplicity u f)-int(multiplicity u g)"
     using excessive by arith
   have positive: "0<m*(int(multiplicity u h)-int(multiplicity u f)-int(multiplicity u g))"
     by(rule mult_pos_pos[OF m difference])
   have nonpositive: "-delta*int(multiplicity u f)\<le>0"
     by(rule mult_nonpos_nonneg) (use delta in auto)
   show False using balance positive nonpositive by arith
 qed
 show "multiplicity u h\<le>multiplicity u (f*g)"
   using small prime_elem_multiplicity_mult_distrib[OF u f g] by simp
qed

lemma polynomial_two_bracket_fixed_point_of_division:
 fixes f g h q t::"complex poly" and m n r delta::int
 assumes h: "h\<noteq>0" and weight: "r=m+n-delta"
 and first: "[:of_int m:]*f*pderiv g-[:of_int n:]*g*pderiv f=t*h"
 and second: "[:of_int m:]*f*pderiv h-[:of_int r:]*pderiv f*h=0"
 and division: "h*q=f*g"
 shows "[:of_int m:]*f*pderiv q-[:of_int delta:]*pderiv f*q=t*f"
proof -
 have derivative: "pderiv h*q+h*pderiv q=pderiv f*g+f*pderiv g"
   using arg_cong[OF division, where f=pderiv] by(simp add: pderiv_mult algebra_simps)
 have scalar: "([:of_int r:]::complex poly)=[:of_int m:]+[:of_int n:]-[:of_int delta:]"
   using weight by simp
 have cleared: "h*([:of_int m:]*f*pderiv q-[:of_int delta:]*pderiv f*q)=h*(t*f)"
   using derivative first second division by(simp only: scalar) algebra
 show ?thesis using cleared by(simp only: mult_left_cancel[OF h])
qed

lemma polynomial_two_bracket_fixed_point_exists:
 fixes f g h t::"complex poly" and m n r delta::int
 assumes f: "f\<noteq>0" and g: "g\<noteq>0" and h: "h\<noteq>0"
 and m: "0<m" and delta: "0<delta" and weight: "r=m+n-delta"
 and first: "[:of_int m:]*f*pderiv g-[:of_int n:]*g*pderiv f=t*h"
 and second: "[:of_int m:]*f*pderiv h-[:of_int r:]*pderiv f*h=0"
 shows "\<exists>q. h*q=f*g \<and> [:of_int m:]*f*pderiv q-[:of_int delta:]*pderiv f*q=t*f"
proof -
 have divides:
   "h dvd f*g" by(rule polynomial_two_bracket_numerator_divisibility[OF f g h m delta weight first second])
 obtain q where fg: "f*g=h*q" by(rule dvdE[OF divides])
 have division: "h*q=f*g" by(rule fg[symmetric])
 have fixed: "[:of_int m:]*f*pderiv q-[:of_int delta:]*pderiv f*q=t*f"
   by(rule polynomial_two_bracket_fixed_point_of_division[OF h weight first second division])
 show ?thesis using division fixed by blast
qed

section \<open>Homogeneous Centralizer Line\<close>

lemma homogeneous_poisson_centralizer_scalar_ratio:
  fixes f g h :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
    and hh: "weighted_homogeneous rho sigma n h"
    and hfne: "f\<noteq>0" and hm: "m\<noteq>0" and hhne: "h\<noteq>0"
    and hfg: "biv_poisson f g=0" and hfh: "biv_poisson f h=0"
  shows "\<exists>c::complex. g=[:[:c:]:]*h"
proof -
  have hgf: "biv_poisson g f=0" using hfg by (simp add: biv_poisson_def algebra_simps)
  have hhf: "biv_poisson h f=0" using hfh by (simp add: biv_poisson_def algebra_simps)
  note hdg = homogeneous_poisson_derivative_identities[OF hg hf hgf]
  note hdh = homogeneous_poisson_derivative_identities[OF hh hf hhf]
  have nonzero: "([:[:of_int m:]:]*f::complex bivariate)\<noteq>0"
    using hm hfne by simp
  have cross_x_zero: "([:[:of_int m:]:]*f)*(h*biv_dx g-g*biv_dx h)=0"
    using hdg hdh by algebra
  have cross_y_zero: "([:[:of_int m:]:]*f)*(h*biv_dy g-g*biv_dy h)=0"
    using hdg hdh by algebra
  have cross_x: "h*biv_dx g=g*biv_dx h" using cross_x_zero nonzero by simp
  have cross_y: "h*biv_dy g=g*biv_dy h" using cross_y_zero nonzero by simp
  show ?thesis by (rule bivariate_cross_derivatives_constant[OF hhne cross_x cross_y])
qed

section \<open>Poisson Positive Bracket Polynomiality\<close>

lemma two_bracket_numerator_divisibility_of_positive_bracket_weight:
  fixes f g :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
    and hfne: "f\<noteq>0" and hm: "0<m" and hw: "0<rho+sigma"
    and hbr: "biv_poisson f g\<noteq>0"
    and hsecond: "biv_poisson f (biv_poisson f g)=0"
    and hr: "0<m+n-(rho+sigma)"
  shows "biv_poisson f g dvd f*g"
proof -
  let ?h = "biv_poisson f g"
  let ?r = "m+n-(rho+sigma)"
  have hgne: "g\<noteq>0" using hbr by (auto simp: biv_poisson_def)
  have hh: "weighted_homogeneous rho sigma ?r ?h"
    by (rule poisson_weighted_homogeneous_signed[OF hf hg])
  have swap: "biv_poisson ?h f=0"
    using hsecond by (simp add: biv_poisson_def algebra_simps)
  have hmnat: "0<nat m" and hrnat: "0<nat ?r" using hm hr by simp_all
  have hmcast: "int (nat m)=m" and hrcast: "int (nat ?r)=?r"
    using hm hr by simp_all
  obtain c where hc: "c\<noteq>0" and hpow: "?h^nat m=[:[:c:]:]*f^nat ?r"
    using homogeneous_poisson_power_ratio[OF hmnat hrnat hbr hfne,
      where rho=rho and sigma=sigma]
      hh hf swap hmcast hrcast by auto
  show ?thesis
  proof (rule multiplicity_le_imp_dvd[OF hbr])
    fix u :: "complex bivariate" assume prime: "prime u"
    have hu: "prime_elem u" using prime by (simp add: prime_def)
    have count_nat: "nat m*multiplicity u ?h=nat ?r*multiplicity u f"
      by (rule multiplicity_power_ratio[OF hbr hfne hc hpow hu])
    have count: "m*int (multiplicity u ?h)=?r*int (multiplicity u f)"
      using arg_cong[OF count_nat, of int] by (simp only: of_nat_mult hmcast hrcast)
    have small: "multiplicity u ?h\<le>multiplicity u f+multiplicity u g"
    proof (rule ccontr)
      assume not_small: "\<not>multiplicity u ?h\<le>multiplicity u f+multiplicity u g"
      obtain F where hF: "f=u^multiplicity u f*F" and huF: "\<not>u dvd F"
        by (rule bivariate_prime_power_decomposition[OF hfne hu])
      obtain G where hG: "g=u^multiplicity u g*G" and huG: "\<not>u dvd G"
        by (rule bivariate_prime_power_decomposition[OF hgne hu])
      obtain is_y where hdu: "\<not>u dvd biv_deriv is_y u"
        using prime_polynomial_pderiv_not_dvd[OF hu] by blast
      have high: "u^(multiplicity u f+multiplicity u g) dvd ?h"
        by (rule multiplicity_dvd') (use not_small in arith)
      note bracket_id = homogeneous_poisson_euler_bracket_identities[OF hf hg]
      obtain t :: "complex bivariate" where he:
        "[:[:of_int m:]:]*f*biv_deriv is_y g-[:[:of_int n:]:]*g*biv_deriv is_y f=t*?h"
      proof (cases is_y)
        case True
        show thesis by (rule that[of "-[:[:of_int rho:]:]*biv_monom 1 1 0"])
          (use bracket_id True in \<open>simp add: biv_deriv_def algebra_simps\<close>)
      next
        case False
        show thesis by (rule that[of "[:[:of_int sigma:]:]*biv_monom 1 0 1"])
          (use bracket_id False in \<open>simp add: biv_deriv_def algebra_simps\<close>)
      qed
      have expanded:
        "[:[:of_int m:]:]*(u^multiplicity u f*F)*biv_deriv is_y (u^multiplicity u g*G)-
          [:[:of_int n:]:]*(u^multiplicity u g*G)*biv_deriv is_y (u^multiplicity u f*F)=t*?h"
        using he by (simp only: hF[symmetric] hG[symmetric])

      have resonance: "m*int (multiplicity u g)=n*int (multiplicity u f)"
        by (rule prime_high_bracket_forces_multiplicity_resonance[OF hu huF huG hdu high expanded])
      have balance: "m*(int (multiplicity u ?h)-int (multiplicity u f)-int (multiplicity u g))=
          -(rho+sigma)*int (multiplicity u f)"
        using count resonance by algebra
      have delta: "0<int (multiplicity u ?h)-int (multiplicity u f)-int (multiplicity u g)"
        using not_small by arith
      have positive: "0<m*(int (multiplicity u ?h)-int (multiplicity u f)-int (multiplicity u g))"
        by (rule mult_pos_pos[OF hm delta])
      have nonpositive: "-(rho+sigma)*int (multiplicity u f)\<le>0"
        by (rule mult_nonpos_nonneg) (use hw in auto)
      show False using balance positive nonpositive by arith
    qed
    show "multiplicity u ?h\<le>multiplicity u (f*g)"
      using small prime_elem_multiplicity_mult_distrib[OF hu hfne hgne] by simp
  qed
qed

section \<open>Polynomial Quotient Weight Lattice\<close>

definition PolynomialWeightLattice::"int\<Rightarrow>int\<Rightarrow>int\<Rightarrow>complex poly\<Rightarrow>bool" where
 "PolynomialWeightLattice rho a m f \<longleftrightarrow>(\<forall>j. coeff f j\<noteq>0 \<longrightarrow>rho dvd m-a*int j)"

text \<open>Finite coefficient projection is a native proof adaptation of the
source character argument. Actual homogeneous multiplication and cancellation
produce the quotient lattice. No character, support lattice, or division is
supplied as a new hypothesis. These native helpers receive no source credit.\<close>

definition native_weight_component::"int\<Rightarrow>int\<Rightarrow>int\<Rightarrow>complex poly\<Rightarrow>complex poly" where
 "native_weight_component rho a m f=(\<Sum>j\<le>Polynomial.degree f.
  monom (if rho dvd m-a*int j then coeff f j else 0) j)"
lemma native_weight_component_coeff:
 "coeff(native_weight_component rho a m f) j=
  (if rho dvd m-a*int j then coeff f j else 0)"
proof (cases "j\<le>Polynomial.degree f")
 case True then show ?thesis
  by(simp add: native_weight_component_def coeff_sum coeff_monom sum.delta)
next
 case False
 have "coeff f j=0" by(rule coeff_eq_0)(use False in arith)
 then show ?thesis using False
  by(simp add: native_weight_component_def coeff_sum coeff_monom sum.delta)
qed
lemma native_weight_component_eq_iff:
 "native_weight_component rho a m f=f \<longleftrightarrow>PolynomialWeightLattice rho a m f"
proof
 assume equality: "native_weight_component rho a m f=f"
 show "PolynomialWeightLattice rho a m f"
 unfolding PolynomialWeightLattice_def
 proof(intro allI impI)
  fix j assume nz: "coeff f j\<noteq>0"
  have projected: "coeff(native_weight_component rho a m f) j=coeff f j"
   using equality by simp
  show "rho dvd m-a*int j"
   using projected nz by(cases "rho dvd m-a*int j")
    (simp_all add: native_weight_component_coeff)
 qed
next
 assume lattice: "PolynomialWeightLattice rho a m f"
 show "native_weight_component rho a m f=f"
  by(rule poly_eqI)(use lattice in \<open>auto simp: PolynomialWeightLattice_def native_weight_component_coeff\<close>)
qed
lemma native_weight_component_shift:
 fixes rho a r delta::int and i k::nat
 assumes weight: "rho dvd r-a*int i" and bound: "i\<le>k"
 shows "rho dvd (r+delta)-a*int k \<longleftrightarrow>rho dvd delta-a*int(k-i)"
proof -
 have equality: "(r+delta)-a*int k=(r-a*int i)+(delta-a*int(k-i))"
  using bound by(simp add: of_nat_diff algebra_simps)
 show ?thesis
 proof
  assume target: "rho dvd (r+delta)-a*int k"
  have "rho dvd ((r+delta)-a*int k)-(r-a*int i)"
   by(rule dvd_diff[OF target weight])
  then show "rho dvd delta-a*int(k-i)" by(simp only: equality; simp)
 next
  assume quotient: "rho dvd delta-a*int(k-i)"
  show "rho dvd (r+delta)-a*int k"
   unfolding equality by(rule dvd_add[OF weight quotient])
 qed
qed
lemma native_weight_component_mult:
 assumes lattice: "PolynomialWeightLattice rho a r h"
 shows "native_weight_component rho a (r+delta)(h*q)=h*native_weight_component rho a delta q"
proof(rule poly_eqI)
 fix k
 have coefficient_identity: "(if rho dvd (r+delta)-a*int k then coeff h i*coeff q(k-i) else 0)=
  coeff h i*coeff(native_weight_component rho a delta q)(k-i)"
  if bound: "i\<le>k" for i
 proof(cases "coeff h i=0")
  case True then show ?thesis by simp
 next
  case False
  have hw: "rho dvd r-a*int i"
   using lattice False by(simp add: PolynomialWeightLattice_def)
  show ?thesis
   by(simp only: native_weight_component_coeff native_weight_component_shift[OF hw bound]; simp)
 qed
 have distribute: "(if rho dvd (r+delta)-a*int k then
   (\<Sum>i\<le>k. coeff h i*coeff q(k-i)) else 0)=
   (\<Sum>i\<le>k. if rho dvd (r+delta)-a*int k then coeff h i*coeff q(k-i) else 0)"
  by(cases "rho dvd (r+delta)-a*int k") simp_all
 show "coeff(native_weight_component rho a (r+delta)(h*q)) k=
  coeff(h*native_weight_component rho a delta q) k"
 proof -
  have "coeff(native_weight_component rho a (r+delta)(h*q)) k=
   (if rho dvd (r+delta)-a*int k then
    (\<Sum>i\<le>k. coeff h i*coeff q(k-i)) else 0)"
   by(simp only: native_weight_component_coeff coeff_mult)
  also have "\<dots>=(\<Sum>i\<le>k. if rho dvd (r+delta)-a*int k then coeff h i*coeff q(k-i) else 0)"
   by(rule distribute)
  also have "\<dots>=(\<Sum>i\<le>k. coeff h i*coeff(native_weight_component rho a delta q)(k-i))"
    by (intro sum.cong refl coefficient_identity) (simp only: atMost_iff)
  also have "\<dots>=coeff(h*native_weight_component rho a delta q) k"
   by(simp only: coeff_mult)
  finally show ?thesis .
 qed
qed
lemma polynomial_quotient_weight_lattice:
 fixes rho::nat and a m n r delta::int and f g h q::"complex poly"
 assumes rho: "0<rho" and h: "h\<noteq>0"
 and fL: "PolynomialWeightLattice(int rho) a m f"
 and gL: "PolynomialWeightLattice(int rho) a n g"
 and hL: "PolynomialWeightLattice(int rho) a r h"
 and weight: "r=m+n-delta" and division: "h*q=f*g"
 shows "PolynomialWeightLattice(int rho) a delta q"
proof -
 have gcomponent: "native_weight_component(int rho) a n g=g"
  using gL by(simp only: native_weight_component_eq_iff)
 have product: "native_weight_component(int rho) a (m+n)(f*g)=f*g"
  by(simp only: native_weight_component_mult[OF fL] gcomponent)
 have combined: "r+delta=m+n" using weight by arith
 have cancel: "h*native_weight_component(int rho) a delta q=h*q"
  using native_weight_component_mult[OF hL, of delta q] product
  by(simp only: combined division)
 have "native_weight_component(int rho) a delta q=q"
  using cancel by(simp only: mult_left_cancel[OF h])
 then show ?thesis by(simp only: native_weight_component_eq_iff)
qed

section \<open>Homogeneous Centralizer Nonpositive\<close>

lemma positive_weight_homogeneous_not_isUnit:
  fixes f :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f" and hm: "0<m"
  shows "\<not>is_unit f"
proof
  assume "is_unit f"
  then obtain U where outer: "f=[:U:]" and unitU: "is_unit U"
    by (rule is_unit_polyE)
  obtain c where inner: "U=[:c:]" and cunit: "c dvd 1"
    using unitU by (rule is_unit_polyE)
  have cnz: "c\<noteq>0" using cunit by auto
  have mem: "(0,0)\<in>biv_support f"
    using outer inner cnz by (simp add: biv_support_def biv_coeff_def)
  have "m=0" using hf mem by (auto simp: weighted_homogeneous_def pair_weight_def)
  then show False using hm by arith
qed

lemma homogeneous_poisson_centralizer_weight_nonnegative:
  fixes f h :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hh: "weighted_homogeneous rho sigma n h"
    and hfne: "f\<noteq>0" and hhne: "h\<noteq>0" and hm: "0<m"
    and hbr: "biv_poisson h f=0"
  shows "0\<le>n"
proof (rule ccontr)
  assume "\<not>0\<le>n"
  then have hn: "n<0" by arith
  obtain a where na: "-n=int (Suc a)"
  proof -
    have "0<nat (-n)" using hn by simp
    then obtain a where "nat (-n)=Suc a" by (cases "nat (-n)") auto
    then show thesis using that[of a] hn by simp
  qed
  obtain b where mb: "m=int (Suc b)"
  proof -
    have "0<nat m" using hm by simp
    then obtain b where "nat m=Suc b" by (cases "nat m") auto
    then show thesis using that[of b] hm by simp
  qed
  note der = homogeneous_poisson_derivative_identities[OF hh hf hbr]
  have zero: "biv_deriv is_y (f^Suc a*h^Suc b)=0" for is_y
  proof -
    have hi: "[:[:of_int m:]:]*(f*biv_deriv is_y h)=[:[:of_int n:]:]*(h*biv_deriv is_y f)"
      using der by (cases is_y) (simp_all add: biv_deriv_def)
    have n_eq: "n=-int (Suc a)" using na by arith
    have ncast: "(of_int n::complex)=-of_nat (Suc a)" by (simp add: n_eq)
    have mcast: "(of_int m::complex)=of_nat (Suc b)" by (simp only: mb of_int_of_nat_eq)
    have scalar_n: "([:[:of_int n:]:]::complex bivariate)=-of_nat (Suc a)"
      by (simp add: ncast of_nat_poly)
    have scalar_m: "([:[:of_int m:]:]::complex bivariate)=of_nat (Suc b)"
      by (simp add: mcast of_nat_poly)
    have balance: "of_nat (Suc a)*h*biv_deriv is_y f + of_nat (Suc b)*f*biv_deriv is_y h=0"
      using hi by (simp only: scalar_n scalar_m) algebra
    have dmul: "biv_deriv is_y (F*G)=biv_deriv is_y F*G+F*biv_deriv is_y G" for F G
      by (cases is_y) (simp_all add: biv_deriv_def biv_dx_mult biv_dy_mult)
    have dpow: "biv_deriv is_y (F^Suc k)=of_nat (Suc k)*F^k*biv_deriv is_y F" for F k
      by (cases is_y)
         (simp_all only: biv_deriv_def if_True if_False biv_dx_power_Suc biv_dy_power_Suc)
    have factor: "biv_deriv is_y (f^Suc a*h^Suc b)=
        f^a*h^b*(of_nat (Suc a)*h*biv_deriv is_y f+of_nat (Suc b)*f*biv_deriv is_y h)"
      by (simp only: dmul dpow) (simp only: power_Suc; algebra)
    show ?thesis by (simp only: factor balance mult_zero_right)
  qed
  have dx: "1*biv_dx (f^Suc a*h^Suc b)=(f^Suc a*h^Suc b)*biv_dx 1"
    using zero[of False] by (simp add: biv_deriv_def)
  have dy: "1*biv_dy (f^Suc a*h^Suc b)=(f^Suc a*h^Suc b)*biv_dy 1"
    using zero[of True] by (simp add: biv_deriv_def)
  obtain c where scalar: "f^Suc a*h^Suc b=[:[:c:]:]*1"
    using bivariate_cross_derivatives_constant[OF one_neq_zero dx dy] by blast
  have cnz: "c\<noteq>0" using scalar hfne hhne by auto
  have "is_unit (f^Suc a*h^Suc b)"
    using scalar bivariate_scalar_unit[OF cnz] by simp
  then have "is_unit f" by (simp add: is_unit_mult_iff is_unit_power_iff)
  then show False using positive_weight_homogeneous_not_isUnit[OF hf hm] by contradiction
qed

lemma homogeneous_poisson_centralizer_weight_zero_constant:
  fixes f h :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hh: "weighted_homogeneous rho sigma 0 h"
    and hfne: "f\<noteq>0" and hm: "m\<noteq>0" and hbr: "biv_poisson f h=0"
  shows "\<exists>c::complex. h=[:[:c:]:]"
proof -
  note der = homogeneous_poisson_derivative_identities[OF hf hh hbr]
  have cnz: "([:[:of_int m:]:]::complex bivariate)\<noteq>0" using hm by simp
  have dx: "biv_dx h=0" and dy: "biv_dy h=0"
    using der cnz hfne by auto
  have cross_x: "1*biv_dx h=h*biv_dx 1" using dx by simp
  have cross_y: "1*biv_dy h=h*biv_dy 1" using dy by simp
  show ?thesis using bivariate_cross_derivatives_constant[OF one_neq_zero cross_x cross_y] by simp
qed

lemma poisson_homogeneous_fixed_point_of_constant_bracket:
  fixes f g :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
    and hc: "c\<noteq>0" and hbr: "biv_poisson f g=[:[:c:]:]"
  shows "\<exists>F. weighted_homogeneous rho sigma (rho+sigma) F \<and> biv_poisson f F=f"
proof -
  let ?F = "[:[:inverse c:]:]*(f*g)"
  have div: "biv_poisson f g*?F=f*g"
    by (rule biv_eqI) (use hbr hc in \<open>simp add: mult.assoc[symmetric]\<close>)
  have br: "biv_poisson f g\<noteq>0" using hbr hc by simp
  have second: "biv_poisson f (biv_poisson f g)=0"
    by (simp only: hbr) (simp add: biv_poisson_def)
  have fixed: "biv_poisson f ?F=f \<and> weighted_homogeneous rho sigma (rho+sigma) ?F"
    by (rule poisson_fixed_point_of_two_brackets_and_division[OF hf hg br second div])
  show ?thesis using fixed by blast
qed

lemma poisson_homogeneous_fixed_point_of_nonpositive_bracket_weight:
  fixes f g :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
    and hfne: "f\<noteq>0" and hm: "0<m"
    and hbr: "biv_poisson f g\<noteq>0"
    and hsecond: "biv_poisson f (biv_poisson f g)=0"
    and hweight: "m+n-(rho+sigma)\<le>0"
  shows "\<exists>F. weighted_homogeneous rho sigma (rho+sigma) F \<and> biv_poisson f F=f"
proof -
  have hh: "weighted_homogeneous rho sigma (m+n-(rho+sigma)) (biv_poisson f g)"
    by (rule poisson_weighted_homogeneous_signed[OF hf hg])
  have swap: "biv_poisson (biv_poisson f g) f=0"
    using hsecond by (simp add: biv_poisson_def algebra_simps)
  have nonnegative: "0\<le>m+n-(rho+sigma)"
    by (rule homogeneous_poisson_centralizer_weight_nonnegative[OF hf hh hfne hbr hm swap])
  have weight_zero: "m+n-(rho+sigma)=0" using hweight nonnegative by arith
  have hz: "weighted_homogeneous rho sigma 0 (biv_poisson f g)" using hh weight_zero by simp
  have mnz: "m\<noteq>0" using hm by arith
  obtain c where scalar_bracket: "biv_poisson f g=[:[:c:]:]"
    using homogeneous_poisson_centralizer_weight_zero_constant[OF hf hz hfne mnz hsecond] by blast
  have cnz: "c\<noteq>0" using hbr scalar_bracket by auto
  show ?thesis
    by (rule poisson_homogeneous_fixed_point_of_constant_bracket[OF hf hg cnz scalar_bracket])
qed

section \<open>Poisson Two Bracket Polynomiality\<close>

lemma poisson_homogeneous_fixed_point_of_two_brackets:
  fixes f g :: "complex bivariate"
  assumes hf: "weighted_homogeneous rho sigma m f"
    and hg: "weighted_homogeneous rho sigma n g"
    and hfne: "f\<noteq>0" and hm: "0<m" and hw: "0<rho+sigma"
    and hbr: "biv_poisson f g\<noteq>0"
    and hsecond: "biv_poisson f (biv_poisson f g)=0"
  shows "\<exists>F. weighted_homogeneous rho sigma (rho+sigma) F \<and> biv_poisson f F=f"
proof (cases "0<m+n-(rho+sigma)")
  case True
  have div: "biv_poisson f g dvd f*g"
    by (rule two_bracket_numerator_divisibility_of_positive_bracket_weight[OF hf hg hfne hm hw hbr hsecond True])
  obtain F where quotient: "f*g=biv_poisson f g*F" using div by (auto simp: dvd_def)
  have fixed: "biv_poisson f F=f \<and> weighted_homogeneous rho sigma (rho+sigma) F"
    by (rule poisson_fixed_point_of_two_brackets_and_division[OF hf hg hbr hsecond quotient[symmetric]])
  show ?thesis using fixed by blast
next
  case False
  then have nonpositive: "m+n-(rho+sigma)\<le>0" by arith
  show ?thesis
    by (rule poisson_homogeneous_fixed_point_of_nonpositive_bracket_weight[OF hf hg hfne hm hbr hsecond nonpositive])
qed

end
