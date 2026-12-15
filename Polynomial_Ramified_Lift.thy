theory Polynomial_Ramified_Lift
  imports Ramified_Cut_History Bivariate_Weighted_Symbols
begin

text \<open>Faithful embedding of complex polynomial Weyl operators into the ramified Laurent
differential-operator algebra, preserving PBW support, weighted degrees, commutators,
and cut-face polynomials.\<close>

section \<open>Polynomial lift data\<close>

definition polynomial_ramified_pbw_data :: "nat \<Rightarrow> complex poly_operator \<Rightarrow> ramified_pbw_coefficients" where
  "polynomial_ramified_pbw_data l P=
    (\<Sum>u\<in>biv_support (pbw_symbol P). Poly_Mapping.single (snd u)
      (Poly_Mapping.single (int l*int(fst u)) (biv_coeff (pbw_symbol P) (fst u) (snd u))))"

definition polynomial_ramified_lift :: "nat \<Rightarrow> complex poly_operator \<Rightarrow> laurent_operator" where
  "polynomial_ramified_lift l P=ramified_normal_eval l (polynomial_ramified_pbw_data l P)"

lemma polynomial_ramified_lift_finite_sum:
  "polynomial_ramified_lift l P=
    (\<Sum>u\<in>biv_support (pbw_symbol P).
      laurent_comp (ramified_coeff_mul (Poly_Mapping.single (int l*int(fst u))
        (biv_coeff (pbw_symbol P) (fst u) (snd u)))) (ramified_derivative l ^^ snd u))"
  by (simp only: polynomial_ramified_lift_def polynomial_ramified_pbw_data_def
    ramified_normal_eval_sum[OF finite_biv_support] ramified_normal_eval_single)

lemma polynomial_ramified_lift_carrier:
  "polynomial_ramified_lift l P\<in>ramified_operator_algebra l"
proof -
  have atoms:
    "(\<Sum>u\<in>biv_support (pbw_symbol P).
      laurent_comp (ramified_coeff_mul (Poly_Mapping.single (int l*int(fst u))
        (biv_coeff (pbw_symbol P) (fst u) (snd u)))) (ramified_derivative l ^^ snd u))
      \<in>ramified_operator_algebra l"
  proof (rule ramified_algebra_sum[OF finite_biv_support])
    fix u assume "u\<in>biv_support (pbw_symbol P)"
    show "laurent_comp (ramified_coeff_mul (Poly_Mapping.single (int l*int(fst u))
        (biv_coeff (pbw_symbol P) (fst u) (snd u)))) (ramified_derivative l ^^ snd u)
        \<in>ramified_operator_algebra l"
      using normal_atom_mem normal_span_le_operator by blast
  qed
  show ?thesis by (simp only: polynomial_ramified_lift_finite_sum; rule atoms)
qed

lemma polynomial_ramified_lift_pbwCoeffs:
  assumes l: "0<l"
  shows "ramified_pbw_coeffs l (polynomial_ramified_lift l P)=polynomial_ramified_pbw_data l P"
  by (rule ramified_pbw_coeffs_eq_of_eval[OF l polynomial_ramified_lift_carrier])
    (simp only: polynomial_ramified_lift_def)

lemma polynomial_ramified_lift_pbwCoeff_finset:
  assumes l: "0<l"
  shows "ramified_pbw_coeff l (polynomial_ramified_lift l P) i j=
    (\<Sum>u\<in>biv_support (pbw_symbol P).
      if snd u=j then if int l*int(fst u)=i then biv_coeff (pbw_symbol P) (fst u) (snd u) else 0 else 0)"
proof -
  have nested: "\<And>u::nat\<times>nat. Poly_Mapping.lookup
    (Poly_Mapping.lookup (Poly_Mapping.single (snd u)
      (Poly_Mapping.single (int l*int(fst u)) (biv_coeff (pbw_symbol P) (fst u) (snd u)))) j) i=
      (if snd u=j then if int l*int(fst u)=i then biv_coeff (pbw_symbol P) (fst u) (snd u) else 0 else 0)"
    by (simp add: Poly_Mapping.lookup_single when_def split: if_splits)
  show ?thesis by (simp only: ramified_pbw_coeff_def polynomial_ramified_lift_pbwCoeffs[OF l]
    polynomial_ramified_pbw_data_def Poly_Mapping.lookup_sum nested)
qed

lemma polynomial_ramified_lift_pbwCoeff_scaled:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "ramified_pbw_coeff l (polynomial_ramified_lift l P) (int l*int i) j=pbw_coeff P i j"
proof -
  have index: "\<And>u::nat\<times>nat. int l*int(fst u)=int l*int i \<longleftrightarrow> fst u=i"
    using l by simp
  have pointwise: "\<And>u. (if snd u=j then if int l*int(fst u)=int l*int i
      then biv_coeff (pbw_symbol P) (fst u) (snd u) else 0 else 0)=
    (if u=(i,j) then biv_coeff (pbw_symbol P) i j else 0)"
    using l by (auto simp: index prod_eq_iff)
  have coefficient: "ramified_pbw_coeff l (polynomial_ramified_lift l P) (int l*int i) j=
    (if (i,j)\<in>biv_support (pbw_symbol P) then biv_coeff (pbw_symbol P) i j else 0)"
    by (simp only: polynomial_ramified_lift_pbwCoeff_finset[OF l] pointwise
        sum.delta[OF finite_biv_support])
  show ?thesis using coefficient
    by (simp add: biv_support_def weyl_symbol_coeff[OF P])
qed

lemma polynomial_ramified_lift_pbwCoeff_zero_off_scaled:
  assumes l: "0<l" and off: "\<And>a::nat. i\<noteq>int l*int a"
  shows "ramified_pbw_coeff l (polynomial_ramified_lift l P) i j=0"
proof -
  have terms: "\<And>u. (if snd u=j then if int l*int(fst u)=i
    then biv_coeff (pbw_symbol P) (fst u) (snd u) else 0 else 0)=0"
  proof -
    fix u :: "nat\<times>nat"
    have index: "int l*int(fst u)\<noteq>i" using off[of "fst u"] by auto
    show "(if snd u=j then if int l*int(fst u)=i
      then biv_coeff (pbw_symbol P) (fst u) (snd u) else 0 else 0)=0" using index by simp
  qed
  show ?thesis
    by (simp only: polynomial_ramified_lift_pbwCoeff_finset[OF l] terms sum.neutral_const)
qed

lemma polynomial_ramified_lift_injective:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and Q: "Q\<in>weyl_algebra" and equal: "polynomial_ramified_lift l P=polynomial_ramified_lift l Q"
  shows "P=Q"
proof (rule weyl_pbw_injective[OF P Q])
  fix i j
  have "ramified_pbw_coeff l (polynomial_ramified_lift l P) (int l*int i) j=
    ramified_pbw_coeff l (polynomial_ramified_lift l Q) (int l*int i) j"
    using equal by simp
  then show "pbw_coeff P i j=pbw_coeff Q i j"
    by (simp only: polynomial_ramified_lift_pbwCoeff_scaled[OF l P]
      polynomial_ramified_lift_pbwCoeff_scaled[OF l Q])
qed

section \<open>The ramified lift homomorphism\<close>

lemma ramifiedOperator_eq_of_pbwCoeff:
  assumes l: "0<l" and P: "P\<in>ramified_operator_algebra l" and Q: "Q\<in>ramified_operator_algebra l"
    and coefficients: "\<And>i j. ramified_pbw_coeff l P i j=ramified_pbw_coeff l Q i j"
  shows "P=Q"
proof -
  have data: "ramified_pbw_coeffs l P=ramified_pbw_coeffs l Q"
  proof (rule poly_mapping_eqI)
    fix j
    show "Poly_Mapping.lookup (ramified_pbw_coeffs l P) j=Poly_Mapping.lookup (ramified_pbw_coeffs l Q) j"
    proof (rule poly_mapping_eqI)
      fix i
      show "Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l P) j) i=
        Poly_Mapping.lookup (Poly_Mapping.lookup (ramified_pbw_coeffs l Q) j) i"
        using coefficients[of i j] by (simp only: ramified_pbw_coeff_def)
    qed
  qed
  show ?thesis using data ramified_pbw_coeffs_eval[OF l P] ramified_pbw_coeffs_eval[OF l Q] by metis
qed

lemma lift_ramified_coefficient_add:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l" and U: "U\<in>ramified_operator_algebra l"
  shows "ramified_pbw_coeff l (T+U) i j=ramified_pbw_coeff l T i j+ramified_pbw_coeff l U i j"
  by (simp add: ramified_pbw_coeff_def ramified_pbw_coeffs_add[OF l T U] Poly_Mapping.lookup_add)

lemma lift_ramified_coefficient_smult:
  assumes l: "0<l" and T: "T\<in>ramified_operator_algebra l"
  shows "ramified_pbw_coeff l (normal_smult c T) i j=c*ramified_pbw_coeff l T i j"
  by (simp add: ramified_pbw_coeff_def ramified_pbw_coeffs_smult[OF l T]
    ramified_pbw_smult_lookup laurent_smult_lookup)

lemma polynomial_ramified_lift_add:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
  shows "polynomial_ramified_lift l (P+Q)=polynomial_ramified_lift l P+polynomial_ramified_lift l Q"
proof -
  have PQ: "P+Q\<in>weyl_algebra" using P Q by (auto simp: weyl_algebra_def intro: op_adjoin.add)
  have image:
    "polynomial_ramified_lift l P+polynomial_ramified_lift l Q\<in>ramified_operator_algebra l"
    by (rule ramified_algebra_add[OF polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier])
  show ?thesis
  proof (rule ramifiedOperator_eq_of_pbwCoeff[OF l polynomial_ramified_lift_carrier image])
    fix i j
    show "ramified_pbw_coeff l (polynomial_ramified_lift l (P+Q)) i j=
      ramified_pbw_coeff l (polynomial_ramified_lift l P+polynomial_ramified_lift l Q) i j"
    proof (cases "\<exists>a::nat. i=int l*int a")
      case True
      then obtain a where i: "i=int l*int a" by blast
      show ?thesis
        by (simp only: i
            lift_ramified_coefficient_add[OF l polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier]
        polynomial_ramified_lift_pbwCoeff_scaled[OF l PQ] polynomial_ramified_lift_pbwCoeff_scaled[OF l P]
        polynomial_ramified_lift_pbwCoeff_scaled[OF l Q] pbw_coeff_add)
    next
      case False
      have off: "\<And>a::nat. i\<noteq>int l*int a" using False by blast
      show ?thesis
        by (simp only: lift_ramified_coefficient_add[OF l polynomial_ramified_lift_carrier polynomial_ramified_lift_carrier]
        polynomial_ramified_lift_pbwCoeff_zero_off_scaled[OF l off] add_0)
    qed
  qed
qed

lemma polynomial_ramified_lift_smult:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "polynomial_ramified_lift l (\<lambda>p. smult c (P p))=normal_smult c (polynomial_ramified_lift l P)"
proof -
  have scaled: "(\<lambda>p. smult c (P p))\<in>weyl_algebra"
    using P by (auto simp: weyl_algebra_def intro: op_adjoin_smult)
  have image: "normal_smult c (polynomial_ramified_lift l P)\<in>ramified_operator_algebra l"
    by (rule ramified_algebra_smult[OF polynomial_ramified_lift_carrier])
  show ?thesis
  proof (rule ramifiedOperator_eq_of_pbwCoeff[OF l polynomial_ramified_lift_carrier image])
    fix i j
    show "ramified_pbw_coeff l (polynomial_ramified_lift l (\<lambda>p. smult c (P p))) i j=
      ramified_pbw_coeff l (normal_smult c (polynomial_ramified_lift l P)) i j"
    proof (cases "\<exists>a::nat. i=int l*int a")
      case True
      then obtain a where i: "i=int l*int a" by blast
      show ?thesis
        by (simp only: i lift_ramified_coefficient_smult[OF l polynomial_ramified_lift_carrier]
        polynomial_ramified_lift_pbwCoeff_scaled[OF l scaled] polynomial_ramified_lift_pbwCoeff_scaled[OF l P]
        pbw_coeff_smult)
    next
      case False
      have off: "\<And>a::nat. i\<noteq>int l*int a" using False by blast
      show ?thesis
        by (simp only: lift_ramified_coefficient_smult[OF l polynomial_ramified_lift_carrier]
        polynomial_ramified_lift_pbwCoeff_zero_off_scaled[OF l off] mult_zero_right)
    qed
  qed
qed

lemma polynomial_ramified_lift_atom:
  "polynomial_ramified_lift l (normal_monomial a b)=
    laurent_comp (ramified_coeff_mul (laurent_T (int l*int a))) (ramified_derivative l ^^ b)"
proof -
  have support: "biv_support (biv_monom (1::complex) a b)={(a,b)}"
    by (auto simp: biv_support_def prod_eq_iff)
  show ?thesis
    by (simp add: polynomial_ramified_lift_finite_sum pbw_symbol_normal_monomial support
        laurent_T_def)
qed

lemma polynomial_ramified_lift_id:
  "polynomial_ramified_lift l id=id"
  using polynomial_ramified_lift_atom[where a=0 and b=0 and l=l]
  by (simp add: laurent_T_def ramified_coeff_mul_one)

lemma polynomial_ramified_lift_x:
  "polynomial_ramified_lift l (x_op::complex poly_operator)=ramified_coeff_gen l (laurent_T (int l))"
proof -
  have atom: "normal_monomial 1 0=(x_op::complex poly_operator)"
    by (simp add: normal_monomial_def funpow_Suc_right)
  show ?thesis using polynomial_ramified_lift_atom[where a=1 and b=0 and l=l]
    by (simp only: atom of_nat_1 mult_1_right funpow.simps(1) laurent_comp_id
        ramified_coeff_gen_def)
qed

lemma polynomial_ramified_lift_y:
  "polynomial_ramified_lift l (y_op::complex poly_operator)=ramified_Y_gen l"
proof -
  have atom: "normal_monomial 0 1=(y_op::complex poly_operator)"
    by (simp add: normal_monomial_def funpow_Suc_right)
  have expanded: "polynomial_ramified_lift l (y_op::complex poly_operator)=
    laurent_comp (ramified_coeff_mul (laurent_T 0)) (ramified_derivative l ^^ 1)"
    using polynomial_ramified_lift_atom[where a=0 and b=1 and l=l]
    by (simp only: atom of_nat_0 mult_zero_right)
  show ?thesis using expanded by (simp add: laurent_T_def ramified_coeff_mul_one
    ramified_Y_gen_def laurent_comp_id)
qed

lemma polynomial_ramified_lift_scalar:
  assumes l: "0<l"
  shows "polynomial_ramified_lift l (op_scalar c)=normal_smult c id"
proof -
  have carrier: "(id::complex poly_operator)\<in>weyl_algebra" by (simp add: weyl_algebra_def)
  show ?thesis using polynomial_ramified_lift_smult[OF l carrier, where c=c]
    by (simp add: op_scalar_def polynomial_ramified_lift_id)
qed

lemma polynomial_ramified_lift_diff:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
  shows "polynomial_ramified_lift l (P-Q)=polynomial_ramified_lift l P-polynomial_ramified_lift l Q"
proof -
  have negative: "(\<lambda>p. smult (-1) (Q p))=-Q" by (rule ext) simp
  have Qnegative: "(-Q)\<in>weyl_algebra"
    using op_adjoin_smult[OF Q[unfolded weyl_algebra_def], where c="-1"]
    by (simp only: negative weyl_algebra_def)
  have mapped_negative: "polynomial_ramified_lift l (-Q)=-polynomial_ramified_lift l Q"
    using polynomial_ramified_lift_smult[OF l Q, where c="-1"]
    by (simp only: negative normal_smult_minus_one)
  show ?thesis using polynomial_ramified_lift_add[OF l P Qnegative]
    by (simp only: mapped_negative diff_conv_add_uminus)
qed

lemma polynomial_ramified_lift_zero [simp]:
  "polynomial_ramified_lift l 0=0"
  by (simp add: polynomial_ramified_lift_def polynomial_ramified_pbw_data_def biv_support_def)

lemma polynomial_ramified_lift_sum:
  assumes l: "0<l" and finite: "finite S"
    and carrier: "\<And>u. u\<in>S \<Longrightarrow> F u\<in>(weyl_algebra::complex poly_operator set)"
  shows "polynomial_ramified_lift l (\<Sum>u\<in>S. F u)=(\<Sum>u\<in>S. polynomial_ramified_lift l (F u))"
  using finite carrier
proof (induction S rule: finite_induct)
  case empty
  show ?case by (simp only: sum.empty polynomial_ramified_lift_zero)
next
  case (insert u S)
  have u: "F u\<in>weyl_algebra" using insert.prems by simp
  have all: "\<And>v. v\<in>S \<Longrightarrow> F v\<in>weyl_algebra" using insert.prems by simp
  have sum: "(\<Sum>v\<in>S. F v)\<in>weyl_algebra"
    using all by (auto simp: weyl_algebra_def intro: op_adjoin_sum)
  have ih: "polynomial_ramified_lift l (\<Sum>v\<in>S. F v)=(\<Sum>v\<in>S. polynomial_ramified_lift l (F v))"
    by (rule insert.IH[OF all])
  show ?case by (simp only: sum.insert[OF insert.hyps] polynomial_ramified_lift_add[OF l u sum] ih)
qed

lemma lift_laurent_T_scaled_power:
  "laurent_T (int l*int a)=laurent_T (int l)^a"
proof (induction a)
  case 0
  show ?case by (simp add: laurent_T_def)
next
  case (Suc a)
  have "laurent_T (int l*int(Suc a))=laurent_T (int l)*laurent_T (int l*int a)"
    by (simp only: laurent_T_mult) (simp add: algebra_simps)
  also have "\<dots>=laurent_T (int l)*laurent_T (int l)^a" by (simp only: Suc.IH)
  also have "\<dots>=laurent_T (int l)^Suc a" by (simp only: power_Suc)
  finally show ?case .
qed

lemma lift_scaled_T_derivative:
  assumes l: "0<l"
  shows "ramified_derivative l (laurent_T (int l*int a))=
    laurent_smult (of_nat a) (laurent_T (int l*int(a-1)))"
  using ramified_derivative_X_pow[OF l, where k=a]
  by (simp only: lift_laurent_T_scaled_power)

lemma lift_normal_atom_smult:
  "normal_atom l (laurent_smult c f,n)=normal_smult c (normal_atom l (f,n))"
  by (rule ext) (simp add: normal_atom_def normal_smult_def laurent_comp_def ramified_coeff_mul_def
    laurent_smult_as_multiplication mult.assoc)

lemma lift_atom_as_normal:
  "polynomial_ramified_lift l (normal_monomial a b)=normal_atom l (laurent_T (int l*int a),b)"
  by (simp only: polynomial_ramified_lift_atom normal_atom_def fst_conv snd_conv)

lemma polynomial_ramified_lift_X_mul_atom:
  "polynomial_ramified_lift l (op_comp x_op (normal_monomial a b))=
    laurent_comp (polynomial_ramified_lift l x_op) (polynomial_ramified_lift l (normal_monomial a b))"
  by (simp add: x_normal_monomial polynomial_ramified_lift_atom polynomial_ramified_lift_x
    ramified_coeff_gen_def laurent_comp_assoc[symmetric] Ramified_Laurent_Operators.ramified_coeff_mul_mul laurent_T_mult algebra_simps)

lemma polynomial_ramified_lift_Y_mul_atom:
  assumes l: "0<l"
  shows "polynomial_ramified_lift l (op_comp y_op (normal_monomial a b))=
    laurent_comp (polynomial_ramified_lift l y_op) (polynomial_ramified_lift l (normal_monomial a b))"
proof -
  have scalar_carrier:
    "(\<lambda>p. smult (of_nat a) (normal_monomial (a-1) b p))\<in>(weyl_algebra::complex poly_operator set)"
    by (auto simp: weyl_algebra_def intro: op_adjoin_smult
        normal_monomial_in_weyl[unfolded weyl_algebra_def])
  have lifted: "polynomial_ramified_lift l (op_comp y_op (normal_monomial a b))=
    normal_smult (of_nat a) (polynomial_ramified_lift l (normal_monomial (a-1) b))+
    polynomial_ramified_lift l (normal_monomial a (Suc b))"
    by (simp only: y_normal_monomial
        polynomial_ramified_lift_add[OF l scalar_carrier normal_monomial_in_weyl]
      polynomial_ramified_lift_smult[OF l normal_monomial_in_weyl])
  have target: "laurent_comp (polynomial_ramified_lift l y_op) (polynomial_ramified_lift l (normal_monomial a b))=
    polynomial_ramified_lift l (normal_monomial a (Suc b))+
    normal_smult (of_nat a) (polynomial_ramified_lift l (normal_monomial (a-1) b))"
    by (simp only: polynomial_ramified_lift_y ramified_Y_gen_def lift_atom_as_normal
        normal_atom_derivative
      lift_scaled_T_derivative[OF l] lift_normal_atom_smult)
  show ?thesis using lifted target by (simp add: add.commute)
qed

lemma lift_function_sum_apply:
  fixes F :: "'i \<Rightarrow> 'a \<Rightarrow> 'b::comm_monoid_add"
  assumes "finite S"
  shows "(\<Sum>u\<in>S. F u) x=(\<Sum>u\<in>S. F u x)"
  using assms by (induction S rule: finite_induct) (simp_all add: plus_fun_def zero_fun_def)

lemma lift_poly_comp_sum:
  assumes finite: "finite S" and T: "poly_linear T"
  shows "op_comp T (\<Sum>u\<in>S. F u)=(\<Sum>u\<in>S. op_comp T (F u))"
proof (rule ext)
  fix x
  have application: "(\<Sum>u\<in>S. F u) x=(\<Sum>u\<in>S. F u x)"
    by (rule lift_function_sum_apply[OF finite])
  have image: "T (\<Sum>u\<in>S. F u x)=(\<Sum>u\<in>S. T (F u x))"
    by (rule poly_linear_sum[OF T])
  show "op_comp T (\<Sum>u\<in>S. F u) x=(\<Sum>u\<in>S. op_comp T (F u)) x"
    by (simp only: op_comp_def application image lift_function_sum_apply[OF finite])
qed

lemma lift_poly_comp_smult:
  assumes T: "poly_linear T"
  shows "op_comp T (\<lambda>p. smult c (U p))=(\<lambda>p. smult c (op_comp T U p))"
  using T by (auto simp: poly_linear_def op_comp_def fun_eq_iff)

lemma polynomial_ramified_lift_generator_mul:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and generator: "G=x_op \<or> G=y_op"
  shows "polynomial_ramified_lift l (op_comp G P)=
    laurent_comp (polynomial_ramified_lift l G) (polynomial_ramified_lift l P)"
proof -
  obtain S where finite: "finite S" and reconstruction: "P=finite_normal_sum S (\<lambda>u. pbw_coeff P (fst u) (snd u))"
    using weyl_pbw_reconstruction[OF P] by blast
  let ?c = "\<lambda>u. pbw_coeff P (fst u) (snd u)"
  let ?N = "\<lambda>u. normal_monomial (fst u) (snd u)::complex poly_operator"
  let ?F = "\<lambda>u. (\<lambda>p. smult (?c u) (?N u p))"
  have sum_reconstruction: "P=(\<Sum>u\<in>S. ?F u)"
    using reconstruction
      by (auto simp: finite_normal_sum_def fun_eq_iff lift_function_sum_apply[OF finite])
  have F: "\<And>u. ?F u\<in>weyl_algebra"
    by (auto simp: weyl_algebra_def intro: op_adjoin_smult
        normal_monomial_in_weyl[unfolded weyl_algebra_def])
  have G: "G\<in>weyl_algebra" and linearG: "poly_linear G" using generator by auto
  have product: "\<And>u. op_comp G (?N u)\<in>weyl_algebra"
    using G normal_monomial_in_weyl by (auto simp: weyl_algebra_def intro: op_adjoin.comp)
  have imageG: "laurent_linear (polynomial_ramified_lift l G)"
    by (rule ramified_operator_algebra_linear[OF polynomial_ramified_lift_carrier])
  have atoms: "\<And>u. polynomial_ramified_lift l (op_comp G (?N u))=
    laurent_comp (polynomial_ramified_lift l G) (polynomial_ramified_lift l (?N u))"
    using generator polynomial_ramified_lift_X_mul_atom polynomial_ramified_lift_Y_mul_atom[OF l]
      by blast
  have terms: "\<And>u. polynomial_ramified_lift l (op_comp G (?F u))=
    laurent_comp (polynomial_ramified_lift l G) (polynomial_ramified_lift l (?F u))"
    by (simp only: lift_poly_comp_smult[OF linearG] polynomial_ramified_lift_smult[OF l product]
      polynomial_ramified_lift_smult[OF l normal_monomial_in_weyl] atoms laurent_comp_smult_right[OF imageG])
  have products: "\<And>u. op_comp G (?F u)\<in>weyl_algebra"
    using G F by (auto simp: weyl_algebra_def intro: op_adjoin.comp)
  have "polynomial_ramified_lift l (op_comp G P)=
    (\<Sum>u\<in>S. polynomial_ramified_lift l (op_comp G (?F u)))"
  proof -
    have transported: "polynomial_ramified_lift l (op_comp G P)=
      polynomial_ramified_lift l (op_comp G (\<Sum>u\<in>S. ?F u))"
      by (rule arg_cong[OF sum_reconstruction, of "\<lambda>U. polynomial_ramified_lift l (op_comp G U)"])
    show ?thesis using transported by (simp only: lift_poly_comp_sum[OF finite linearG]
      polynomial_ramified_lift_sum[OF l finite products])
  qed
  also have "\<dots>=(\<Sum>u\<in>S. laurent_comp (polynomial_ramified_lift l G) (polynomial_ramified_lift l (?F u)))"
    by (simp only: terms)
  also have "\<dots>=laurent_comp (polynomial_ramified_lift l G)
    (\<Sum>u\<in>S. polynomial_ramified_lift l (?F u))"
    by (simp only: laurent_comp_sum_right[OF finite imageG])
  also have "\<dots>=laurent_comp (polynomial_ramified_lift l G) (polynomial_ramified_lift l P)"
  proof -
    have transported: "polynomial_ramified_lift l P=polynomial_ramified_lift l (\<Sum>u\<in>S. ?F u)"
      by (rule arg_cong[OF sum_reconstruction])
    have image: "polynomial_ramified_lift l P=(\<Sum>u\<in>S. polynomial_ramified_lift l (?F u))"
      using transported by (simp only: polynomial_ramified_lift_sum[OF l finite F])
    show ?thesis by (simp only: image[symmetric])
  qed
  finally show ?thesis .
qed

lemma polynomial_ramified_lift_X_mul:
  assumes "0<l" "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "polynomial_ramified_lift l (op_comp x_op P)=
    laurent_comp (polynomial_ramified_lift l x_op) (polynomial_ramified_lift l P)"
  by (rule polynomial_ramified_lift_generator_mul[OF assms]) simp

lemma polynomial_ramified_lift_Y_mul:
  assumes "0<l" "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "polynomial_ramified_lift l (op_comp y_op P)=
    laurent_comp (polynomial_ramified_lift l y_op) (polynomial_ramified_lift l P)"
  by (rule polynomial_ramified_lift_generator_mul[OF assms]) simp

lemma polynomial_ramified_lift_comp:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
  shows "polynomial_ramified_lift l (op_comp P Q)=
    laurent_comp (polynomial_ramified_lift l P) (polynomial_ramified_lift l Q)"
proof -
  have all: "\<forall>V\<in>weyl_algebra. polynomial_ramified_lift l (op_comp P V)=
    laurent_comp (polynomial_ramified_lift l P) (polynomial_ramified_lift l V)"
    using P[unfolded weyl_algebra_def]
  proof (induction rule: op_adjoin.induct)
    case (generator T)
    show ?case by (intro ballI polynomial_ramified_lift_generator_mul[OF l])
      (use generator.hyps in auto)
  next
    case (scalar c)
    show ?case
    proof (intro ballI)
      fix V :: "complex poly_operator" assume V: "V\<in>weyl_algebra"
      show "polynomial_ramified_lift l (op_comp (op_scalar c) V)=
        laurent_comp (polynomial_ramified_lift l (op_scalar c)) (polynomial_ramified_lift l V)"
      proof -
        have source: "op_comp (op_scalar c) V=(\<lambda>p. smult c (V p))"
          by (simp add: op_comp_def op_scalar_def)
        show ?thesis by (simp only: source polynomial_ramified_lift_smult[OF l V]
          polynomial_ramified_lift_scalar[OF l] laurent_comp_smult_left laurent_comp_id)
      qed
    qed
  next
    case (add T U)
    have T: "T\<in>weyl_algebra" and U: "U\<in>weyl_algebra"
      using add.hyps by (simp_all only: weyl_algebra_def)
    show ?case
    proof (intro ballI)
      fix V :: "complex poly_operator" assume V: "V\<in>weyl_algebra"
      have TV: "op_comp T V\<in>weyl_algebra" and UV: "op_comp U V\<in>weyl_algebra"
        using T U V by (auto simp: weyl_algebra_def intro: op_adjoin.comp)
      show "polynomial_ramified_lift l (op_comp (T+U) V)=
        laurent_comp (polynomial_ramified_lift l (T+U)) (polynomial_ramified_lift l V)"
        using add.IH V by (auto simp only: op_comp_add_left polynomial_ramified_lift_add[OF l TV UV]
          polynomial_ramified_lift_add[OF l T U] laurent_comp_add_left)
    qed
  next
    case (diff T U)
    have T: "T\<in>weyl_algebra" and U: "U\<in>weyl_algebra"
      using diff.hyps by (simp_all only: weyl_algebra_def)
    show ?case
    proof (intro ballI)
      fix V :: "complex poly_operator" assume V: "V\<in>weyl_algebra"
      have TV: "op_comp T V\<in>weyl_algebra" and UV: "op_comp U V\<in>weyl_algebra"
        using T U V by (auto simp: weyl_algebra_def intro: op_adjoin.comp)
      have distribute: "op_comp (T-U) V=op_comp T V-op_comp U V"
        by (simp add: op_comp_def fun_eq_iff)
      have target: "laurent_comp (polynomial_ramified_lift l T-polynomial_ramified_lift l U) (polynomial_ramified_lift l V)=
        laurent_comp (polynomial_ramified_lift l T) (polynomial_ramified_lift l V)-
        laurent_comp (polynomial_ramified_lift l U) (polynomial_ramified_lift l V)"
        by (simp add: laurent_comp_def fun_eq_iff)
      show "polynomial_ramified_lift l (op_comp (T-U) V)=
        laurent_comp (polynomial_ramified_lift l (T-U)) (polynomial_ramified_lift l V)"
        using diff.IH V by (auto simp only: distribute polynomial_ramified_lift_diff[OF l TV UV]
          polynomial_ramified_lift_diff[OF l T U] target)
    qed
  next
    case (comp T U)
    have T: "T\<in>weyl_algebra" and U: "U\<in>weyl_algebra"
      using comp.hyps by (simp_all only: weyl_algebra_def)
    show ?case
    proof (intro ballI)
      fix V :: "complex poly_operator" assume V: "V\<in>weyl_algebra"
      have UV: "op_comp U V\<in>weyl_algebra" using U V
        by (auto simp: weyl_algebra_def intro: op_adjoin.comp)
      have TU: "polynomial_ramified_lift l (op_comp T U)=
        laurent_comp (polynomial_ramified_lift l T) (polynomial_ramified_lift l U)"
        using comp.IH U by blast
      have TUV: "polynomial_ramified_lift l (op_comp T (op_comp U V))=
        laurent_comp (polynomial_ramified_lift l T) (polynomial_ramified_lift l (op_comp U V))"
        using comp.IH UV by blast
      have UVimage: "polynomial_ramified_lift l (op_comp U V)=
        laurent_comp (polynomial_ramified_lift l U) (polynomial_ramified_lift l V)"
        using comp.IH V by blast
      show "polynomial_ramified_lift l (op_comp (op_comp T U) V)=
        laurent_comp (polynomial_ramified_lift l (op_comp T U)) (polynomial_ramified_lift l V)"
        by (simp only: op_comp_assoc TU TUV UVimage laurent_comp_assoc)
    qed
  qed
  show ?thesis using all Q by blast
qed

lemma polynomial_ramified_lift_commutator:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
  shows "polynomial_ramified_lift l (op_comp Q P-op_comp P Q)=
    laurent_comp (polynomial_ramified_lift l Q) (polynomial_ramified_lift l P)-
    laurent_comp (polynomial_ramified_lift l P) (polynomial_ramified_lift l Q)"
proof -
  have QP: "op_comp Q P\<in>weyl_algebra" and PQ: "op_comp P Q\<in>weyl_algebra"
    using P Q by (auto simp: weyl_algebra_def intro: op_adjoin.comp)
  show ?thesis by (simp only: polynomial_ramified_lift_diff[OF l QP PQ]
    polynomial_ramified_lift_comp[OF l Q P] polynomial_ramified_lift_comp[OF l P Q])
qed

lemma polynomial_ramified_lift_bracket_one:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and bracket: "op_comp Q P-op_comp P Q=id"
  shows "laurent_comp (polynomial_ramified_lift l Q) (polynomial_ramified_lift l P)-
    laurent_comp (polynomial_ramified_lift l P) (polynomial_ramified_lift l Q)=id"
  using polynomial_ramified_lift_commutator[OF l P Q] bracket
  by (simp only: bracket polynomial_ramified_lift_id)

section \<open>Transport of weighted faces\<close>

lemma polynomialRamifiedLift_support_iff_scaled:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "(k,j)\<in>ramified_pbw_support l (polynomial_ramified_lift l P) \<longleftrightarrow>
    (\<exists>i::nat. k=int l*int i \<and> pbw_coeff P i j\<noteq>0)"
proof (cases "\<exists>i::nat. k=int l*int i")
  case True
  then obtain i where k: "k=int l*int i" by blast
  have unique: "\<And>a::nat. int l*int i=int l*int a \<longleftrightarrow> i=a" using l by simp
  show ?thesis using l
    by (simp add: k ramified_pbw_support_mem_iff[OF l polynomial_ramified_lift_carrier]
    polynomial_ramified_lift_pbwCoeff_scaled[OF l P] unique)
next
  case False
  have off: "\<And>i::nat. k\<noteq>int l*int i" using False by blast
  show ?thesis using False
    by (simp add: ramified_pbw_support_mem_iff[OF l polynomial_ramified_lift_carrier]
    polynomial_ramified_lift_pbwCoeff_zero_off_scaled[OF l off])
qed

lemma polynomialRamifiedLift_support_iff_symbol:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "(k,j)\<in>ramified_pbw_support l (polynomial_ramified_lift l P) \<longleftrightarrow>
    (\<exists>i::nat. k=int l*int i \<and> (i,j)\<in>biv_support (pbw_symbol P))"
  by (simp add: polynomialRamifiedLift_support_iff_scaled[OF l P] biv_support_def
      weyl_symbol_coeff[OF P])

lemma polynomialRamifiedLift_weight_scaled:
  "ramified_weight l rho sigma (int l*int i,j)=int l*pair_weight rho sigma (i,j)"
  by (simp add: ramified_weight_def pair_weight_def algebra_simps)

lemma polynomial_ramified_lift_support_image:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "ramified_pbw_support l (polynomial_ramified_lift l P)=
    (\<lambda>u. (int l*int(fst u),snd u)) ` biv_support (pbw_symbol P)"
proof (rule set_eqI)
  fix v::"int\<times>nat"
  obtain k j where v: "v=(k,j)" by (cases v) auto
  show "v\<in>ramified_pbw_support l (polynomial_ramified_lift l P) \<longleftrightarrow>
    v\<in>(\<lambda>u. (int l*int(fst u),snd u)) ` biv_support (pbw_symbol P)"
    by (auto simp: v polynomialRamifiedLift_support_iff_symbol[OF l P] image_iff;
      metis fst_conv snd_conv)
qed

lemma polynomial_ramified_lift_weight_degree:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "ramified_weight_deg l rho sigma (polynomial_ramified_lift l P)=int l*v_degree rho sigma P"
proof (cases "biv_support (pbw_symbol P)={}")
  case True
  have empty: "ramified_pbw_support l (polynomial_ramified_lift l P)={}"
    by (simp only: polynomial_ramified_lift_support_image[OF l P] True image_empty)
  show ?thesis by (simp add: ramified_weight_deg_def empty v_degree_def weighted_degree_def True)
next
  case False
  let ?S = "biv_support (pbw_symbol P)"
  let ?W = "pair_weight rho sigma ` ?S"
  have degree: "weighted_degree rho sigma (pbw_symbol P)=bot.Value (v_degree rho sigma P)"
    using False by (simp add: weighted_degree_def v_degree_def)
  obtain u where u: "u\<in>?S" and weight: "pair_weight rho sigma u=v_degree rho sigma P"
    using weighted_degree_attained[OF degree] by blast
  have point: "(int l*int(fst u),snd u)\<in>ramified_pbw_support l (polynomial_ramified_lift l P)"
    using u by (auto simp: polynomial_ramified_lift_support_image[OF l P])
  have attained: "ramified_weight l rho sigma (int l*int(fst u),snd u)=int l*v_degree rho sigma P"
    using weight by (simp add: polynomialRamifiedLift_weight_scaled prod.collapse)
  have bounded: "\<forall>v\<in>ramified_pbw_support l (polynomial_ramified_lift l P).
    ramified_weight l rho sigma v\<le>int l*v_degree rho sigma P"
  proof (intro ballI)
    fix v assume v: "v\<in>ramified_pbw_support l (polynomial_ramified_lift l P)"
    obtain w where w: "w\<in>?S" and v_eq: "v=(int l*int(fst w),snd w)"
      using v by (auto simp: polynomial_ramified_lift_support_image[OF l P])
    have bound: "pair_weight rho sigma w\<le>v_degree rho sigma P"
      by (rule weighted_degree_support_bound[OF degree w])
    have scaled: "int l*pair_weight rho sigma w\<le>int l*v_degree rho sigma P"
      by (rule mult_left_mono[OF bound]) simp
    show "ramified_weight l rho sigma v\<le>int l*v_degree rho sigma P"
      using scaled by (simp only: v_eq polynomialRamifiedLift_weight_scaled prod.collapse)
  qed
  show ?thesis by (rule ramified_weight_deg_eq_of_attained_upper)
    (use point attained bounded in auto)
qed

lemma polynomial_ramified_lift_leading_support:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
  shows "ramified_leading_support l rho sigma (polynomial_ramified_lift l P)=
    (\<lambda>u. (int l*int(fst u),snd u)) ` biv_support (leading_form rho sigma P)"
proof (rule set_eqI)
  fix v::"int\<times>nat"
  obtain k j where v: "v=(k,j)" by (cases v) auto
  have cancel: "\<And>a b::int. int l*a=int l*b \<longleftrightarrow> a=b" using l by simp
  show "v\<in>ramified_leading_support l rho sigma (polynomial_ramified_lift l P) \<longleftrightarrow>
    v\<in>(\<lambda>u. (int l*int(fst u),snd u)) ` biv_support (leading_form rho sigma P)"
    using l
      by (auto simp: v ramified_leading_support_def
          polynomialRamifiedLift_support_iff_symbol[OF l P]
      polynomial_ramified_lift_weight_degree[OF l P] polynomialRamifiedLift_weight_scaled
      leading_form_def weighted_component_support cancel image_iff)
qed

lemma polynomialRamifiedLift_weightDeg_scaled_of_pos:
  assumes "0<l" "P\<in>(weyl_algebra::complex poly_operator set)" "0<v_degree rho sigma P"
  shows "ramified_weight_deg l rho sigma (polynomial_ramified_lift l P)=int l*v_degree rho sigma P"
  by (rule polynomial_ramified_lift_weight_degree[OF assms(1,2)])

lemma polynomialRamifiedLift_leading_support_iff:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and positive: "0<v_degree rho sigma P"
  shows "(i,j)\<in>biv_support (leading_form rho sigma P) \<longleftrightarrow>
    ((int l*int i,j)\<in>ramified_pbw_support l (polynomial_ramified_lift l P) \<and>
      ramified_weight l rho sigma (int l*int i,j)=
        ramified_weight_deg l rho sigma (polynomial_ramified_lift l P))"
proof -
  have unique: "\<And>a::nat. int l*int i=int l*int a \<longleftrightarrow> i=a" using l by simp
  have cancel: "\<And>a b::int. int l*a=int l*b \<longleftrightarrow> a=b" using l by simp
  show ?thesis using l by (simp add: leading_form_def weighted_component_support
    polynomialRamifiedLift_support_iff_symbol[OF l P] unique cancel
    polynomialRamifiedLift_weight_scaled polynomial_ramified_lift_weight_degree[OF l P])
qed

lemma polynomialRamifiedLift_weight_le_scaled_vDeg:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and divides: "rho dvd int l"
    and member: "(u,n)\<in>ramified_pbw_support l (polynomial_ramified_lift l P)"
  shows "ramified_weight l rho sigma (u,n)\<le>rho*((int l div rho)*v_degree rho sigma P)"
proof -
  have bound: "ramified_weight l rho sigma (u,n)\<le>
    ramified_weight_deg l rho sigma (polynomial_ramified_lift l P)"
    by (rule ramified_weight_deg_upper[OF member])
  have index: "rho*(int l div rho)=int l" using divides
    by (simp add: dvd_mult_div_cancel mult.commute)
  show ?thesis using bound by (simp only: polynomial_ramified_lift_weight_degree[OF l P]
    mult.assoc[symmetric] index)
qed

lemma polynomialFace_point_source_data:
  assumes "(i,j)\<in>biv_support (leading_form rho sigma P)"
  shows "(i,j)\<in>biv_support (pbw_symbol P) \<and> pair_weight rho sigma (i,j)=v_degree rho sigma P"
  using assms by (simp add: leading_form_def weighted_component_support)

lemma polynomialRamifiedLift_face_point:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and divides: "rho dvd int l" and face: "(i,j)\<in>biv_support (leading_form rho sigma P)"
  shows "(int l*int i,j)\<in>ramified_pbw_support l (polynomial_ramified_lift l P) \<and>
    ramified_weight l rho sigma (int l*int i,j)=rho*((int l div rho)*v_degree rho sigma P)"
proof -
  have data: "(i,j)\<in>biv_support (pbw_symbol P)" "pair_weight rho sigma (i,j)=v_degree rho sigma P"
    using polynomialFace_point_source_data[OF face] by auto
  have index: "rho*(int l div rho)=int l" using divides
    by (simp add: dvd_mult_div_cancel mult.commute)
  show ?thesis using l by (auto simp: polynomialRamifiedLift_support_iff_symbol[OF l P]
    polynomialRamifiedLift_weight_scaled data mult.assoc[symmetric] index)
qed

lemma cutPoly_coeff_at_face_point:
  assumes rho: "0<rho" and weight: "pair_weight rho sigma (i,j)=v_degree rho sigma P"
  shows "coeff (cut_poly rho sigma P) j=biv_coeff (leading_form rho sigma P) i j"
proof -
  let ?F = "leading_form rho sigma P"
  have unique: "\<And>a::nat. pair_weight rho sigma (a,j)=v_degree rho sigma P \<Longrightarrow> a=i"
  proof -
    fix a :: nat assume aw: "pair_weight rho sigma (a,j)=v_degree rho sigma P"
    have mul: "int a*rho=int i*rho" using aw weight
      by (simp only: pair_weight_def fst_conv snd_conv; linarith)
    show "a=i" using mul rho by simp
  qed
  have inner: "coeff ?F j=monom (biv_coeff ?F i j) i"
  proof (rule poly_eqI)
    fix a
    have coefficient: "coeff (coeff ?F j) a=
      (if pair_weight rho sigma(a,j)=v_degree rho sigma P then biv_coeff(pbw_symbol P)a j else 0)"
      using weighted_component_coeff[where rho=rho and sigma=sigma and m="v_degree rho sigma P"
        and p="pbw_symbol P" and i=a and j=j]
      by (simp only: leading_form_def biv_coeff_def)
    have chosen: "biv_coeff ?F i j=biv_coeff(pbw_symbol P)i j"
      by (simp only: leading_form_def weighted_component_coeff weight; simp)
    show "coeff (coeff ?F j) a=coeff (monom (biv_coeff ?F i j) i) a"
      using unique[of a] weight by (simp only: coefficient chosen coeff_monom; auto)
  qed
  show ?thesis by (simp only: cut_poly_coeff inner poly_monom power_one mult_1_right)
qed

lemma cutPoly_coeff_at_weight:
  assumes P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and rho: "0<rho" and weight: "pair_weight rho sigma (i,j)=v_degree rho sigma P"
  shows "coeff (cut_poly rho sigma P) j=pbw_coeff P i j"
  by (simp add: cutPoly_coeff_at_face_point[OF rho weight] leading_form_def weighted_component_coeff
    weight weyl_symbol_coeff[OF P])

lemma cutPoly_coeff_nonzero_has_face_point:
  assumes nonzero: "coeff (cut_poly rho sigma P) j\<noteq>0"
  shows "\<exists>i::nat. pair_weight rho sigma (i,j)=v_degree rho sigma P"
proof -
  let ?q = "coeff (leading_form rho sigma P) j"
  have q: "?q\<noteq>0" using nonzero by (auto simp: cut_poly_coeff)
  have c: "coeff ?q (degree ?q)\<noteq>0" using q by simp
  have "pair_weight rho sigma (degree ?q,j)=v_degree rho sigma P"
    using c
      by (auto simp: leading_form_def biv_coeff_def[symmetric] weighted_component_coeff
          split: if_splits)
  then show ?thesis by blast
qed

lemma polynomialRamifiedFace_coeff_at_weight:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and rho: "0<rho" and divides: "rho dvd int l"
    and weight: "pair_weight rho sigma (i,j)=v_degree rho sigma P"
  shows "coeff (ramified_face_polynomial l (polynomial_ramified_lift l P)
    ((int l div rho)*v_degree rho sigma P) (ramified_cut_exponent l rho sigma)) j=
    coeff (cut_poly rho sigma P) j"
proof -
  have index: "rho*(int l div rho)=int l" using divides
    by (simp add: dvd_mult_div_cancel mult.commute)
  have line:
    "(int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int j=int l*int i"
  proof -
    have "(int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int j=
      (rho*(int l div rho))*int i"
      by (simp only: weight[symmetric] pair_weight_def ramified_cut_exponent_def fst_conv snd_conv)
        (simp add: algebra_simps)
    then show ?thesis by (simp only: index)
  qed
  show ?thesis by (simp only: ramified_face_polynomial_coeff line
    polynomial_ramified_lift_pbwCoeff_scaled[OF l P] cutPoly_coeff_at_weight[OF P rho weight])
qed

lemma polynomialRamifiedFace_coeff_nonzero_has_face_point:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and divides: "rho dvd int l"
    and nonzero: "coeff (ramified_face_polynomial l (polynomial_ramified_lift l P)
      ((int l div rho)*v_degree rho sigma P) (ramified_cut_exponent l rho sigma)) j\<noteq>0"
  shows "\<exists>i::nat. pair_weight rho sigma (i,j)=v_degree rho sigma P"
proof -
  have member: "((int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int j,j)
    \<in>ramified_pbw_support l (polynomial_ramified_lift l P)"
    using nonzero by (simp only: ramified_face_polynomial_coeff
      ramified_pbw_support_mem_iff[OF l polynomial_ramified_lift_carrier]) auto
  obtain i where line: "(int l div rho)*v_degree rho sigma P-ramified_cut_exponent l rho sigma*int j=int l*int i"
    using member by (auto simp: polynomialRamifiedLift_support_iff_scaled[OF l P])
  have index: "rho*(int l div rho)=int l" using divides
    by (simp add: dvd_mult_div_cancel mult.commute)
  have rearranged: "(int l div rho)*v_degree rho sigma P=
    ramified_cut_exponent l rho sigma*int j+int l*int i" using line by arith
  have multiplied: "rho*((int l div rho)*v_degree rho sigma P)=
    rho*(ramified_cut_exponent l rho sigma*int j+int l*int i)"
    using rearranged by simp
  have equality: "int l*v_degree rho sigma P=int l*pair_weight rho sigma (i,j)"
  proof -
    have left: "rho*((int l div rho)*v_degree rho sigma P)=int l*v_degree rho sigma P"
      by (simp only: mult.assoc[symmetric] index)
    have right: "rho*(ramified_cut_exponent l rho sigma*int j+int l*int i)=
      int l*pair_weight rho sigma (i,j)"
      by (simp only: distrib_left mult.assoc[symmetric] ramified_cut_exponent_weight[OF divides]
        pair_weight_def fst_conv snd_conv) (simp add: algebra_simps)
    show ?thesis using multiplied by (simp only: left right)
  qed
  have "pair_weight rho sigma (i,j)=v_degree rho sigma P" using equality l by simp
  then show ?thesis by blast
qed

lemma polynomialRamifiedFace_eq_cutPoly:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and rho: "0<rho" and divides: "rho dvd int l"
  shows "ramified_face_polynomial l (polynomial_ramified_lift l P)
    ((int l div rho)*v_degree rho sigma P) (ramified_cut_exponent l rho sigma)=cut_poly rho sigma P"
proof (rule poly_eqI)
  fix j
  let ?F = "ramified_face_polynomial l (polynomial_ramified_lift l P)
    ((int l div rho)*v_degree rho sigma P) (ramified_cut_exponent l rho sigma)"
  show "coeff ?F j=coeff (cut_poly rho sigma P) j"
  proof (cases "\<exists>i::nat. pair_weight rho sigma (i,j)=v_degree rho sigma P")
    case True
    then obtain i where weight: "pair_weight rho sigma (i,j)=v_degree rho sigma P" by blast
    show ?thesis by (rule polynomialRamifiedFace_coeff_at_weight[OF l P rho divides weight])
  next
    case False
    have c: "coeff (cut_poly rho sigma P) j=0"
      using cutPoly_coeff_nonzero_has_face_point[where rho=rho and sigma=sigma and P=P and j=j]
        False
        by blast
    have f: "coeff ?F j=0"
      using polynomialRamifiedFace_coeff_nonzero_has_face_point[OF l P divides, where j=j] False
        by blast
    show ?thesis by (simp only: c f)
  qed
qed

lemma polynomialRamifiedFace_ne_zero_iff_cutPoly:
  assumes "0<l" "P\<in>(weyl_algebra::complex poly_operator set)" "0<rho" "rho dvd int l"
  shows "ramified_face_polynomial l (polynomial_ramified_lift l P)
    ((int l div rho)*v_degree rho sigma P) (ramified_cut_exponent l rho sigma)\<noteq>0 \<longleftrightarrow>
      cut_poly rho sigma P\<noteq>0"
  by (simp only: polynomialRamifiedFace_eq_cutPoly[OF assms])

lemma polynomialRamifiedCut_root_start_on_old_face:
  fixes c :: complex
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)"
    and rho: "0<rho" and divides: "rho dvd int l" and positive: "0<rho+sigma"
    and face: "(i,j)\<in>biv_support (leading_form rho sigma P)"
  defines "r\<equiv>(int l div rho)*v_degree rho sigma P"
    and "k\<equiv>ramified_cut_exponent l rho sigma"
    and "m\<equiv>rootMultiplicity c (cut_poly rho sigma P)"
  shows "((r-k*int m,m)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P)) \<and>
      ramified_weight l rho sigma (r-k*int m,m)=rho*r) \<and>
    (\<forall>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P)) \<longrightarrow>
      ramified_weight l rho sigma (u,n)=rho*r \<longrightarrow> m\<le>n)"
proof -
  have point: "(int l*int i,j)\<in>ramified_pbw_support l (polynomial_ramified_lift l P)"
    and top: "ramified_weight l rho sigma (int l*int i,j)=rho*r"
    using polynomialRamifiedLift_face_point[OF l P divides face] by (auto simp only: r_def)
  have bounded: "\<And>u n. (u,n)\<in>ramified_pbw_support l (polynomial_ramified_lift l P) \<Longrightarrow>
      ramified_weight l rho sigma (u,n)\<le>rho*r"
    using polynomialRamifiedLift_weight_le_scaled_vDeg[OF l P divides] by (simp only: r_def)
  have result: "((r-k*int(rootMultiplicity c (ramified_face_polynomial l (polynomial_ramified_lift l P) r k)),
      rootMultiplicity c (ramified_face_polynomial l (polynomial_ramified_lift l P) r k))
        \<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P)) \<and>
      ramified_weight l rho sigma
        (r-k*int(rootMultiplicity c (ramified_face_polynomial l (polynomial_ramified_lift l P) r k)),
          rootMultiplicity c (ramified_face_polynomial l (polynomial_ramified_lift l P) r k))=rho*r) \<and>
      (\<forall>u n. (u,n)\<in>ramified_pbw_support l (ramified_cut_aut l rho sigma c (polynomial_ramified_lift l P)) \<longrightarrow>
        ramified_weight l rho sigma (u,n)=rho*r \<longrightarrow>
        rootMultiplicity c (ramified_face_polynomial l (polynomial_ramified_lift l P) r k)\<le>n)"
    unfolding k_def
      by (rule ramifiedCutAut_root_start_on_old_face[OF l polynomial_ramified_lift_carrier rho divides positive point top])
      (rule bounded)
  show ?thesis using result
    by (simp only: r_def k_def polynomialRamifiedFace_eq_cutPoly[OF l P rho divides] m_def) auto
qed

section \<open>Images under finite cuts\<close>

definition finite_cut_image :: "nat \<Rightarrow> ramified_cut_data list \<Rightarrow> complex poly_operator \<Rightarrow> laurent_operator" where
  "finite_cut_image l cuts P=ramified_finite_cut_aut l cuts (polynomial_ramified_lift l P)"

lemma finite_cut_image_carrier:
  assumes l: "0<l"
  shows "finite_cut_image l cuts P\<in>ramified_operator_algebra l"
  unfolding finite_cut_image_def
  by (rule ramified_finite_cut_aut_carrier[OF l polynomial_ramified_lift_carrier])

lemma finiteCutImage_bracket_one:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and bracket: "op_comp Q P-op_comp P Q=id"
  shows "laurent_comp (finite_cut_image l cuts Q) (finite_cut_image l cuts P)-
    laurent_comp (finite_cut_image l cuts P) (finite_cut_image l cuts Q)=id"
  unfolding finite_cut_image_def
  by (rule ramified_finite_cut_aut_exact_pair[OF l polynomial_ramified_lift_carrier
    polynomial_ramified_lift_carrier polynomial_ramified_lift_bracket_one[OF l P Q bracket]])

lemma finite_cut_image_cons:
  "finite_cut_image l (a#cuts) P=
    ramified_cut_aut l (cut_rho a) (cut_sigma a) (cut_root a) (finite_cut_image l cuts P)"
  by (simp only: finite_cut_image_def ramified_finite_cut_aut.simps)

lemma finite_cut_image_exact_pair_nonzero:
  assumes l: "0<l" and P: "P\<in>(weyl_algebra::complex poly_operator set)" and Q: "Q\<in>weyl_algebra"
    and bracket: "op_comp Q P-op_comp P Q=id"
  shows "finite_cut_image l cuts P\<noteq>0 \<and> finite_cut_image l cuts Q\<noteq>0"
proof -
  have exact: "laurent_comp (finite_cut_image l cuts Q) (finite_cut_image l cuts P)-
    laurent_comp (finite_cut_image l cuts P) (finite_cut_image l cuts Q)=id"
    by (rule finiteCutImage_bracket_one[OF l P Q bracket])
  have Plinear: "laurent_linear (finite_cut_image l cuts P)" and Qlinear:
    "laurent_linear (finite_cut_image l cuts Q)"
    by (rule ramified_operator_algebra_linear[where l=l], rule finite_cut_image_carrier[OF l])+
  have one_nonzero: "(id::laurent_operator)\<noteq>0"
    by (intro notI) (drule fun_cong[where x="1::ramified_laurent"]; simp)
  show ?thesis using exact Plinear Qlinear one_nonzero
    by (auto simp: laurent_comp_zero_left laurent_comp_zero_right)
qed

end
