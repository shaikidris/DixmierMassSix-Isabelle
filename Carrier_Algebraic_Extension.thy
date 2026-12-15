theory Carrier_Algebraic_Extension
  imports "HOL-Computational_Algebra.Polynomial" "HOL-Analysis.Continuum_Not_Denumerable"
    Free_Word_Quotient Carrier_Weyl_Descent "HOL-Algebra.Finite_Extensions"
    "HOL-Computational_Algebra.Fundamental_Theorem_Algebra"
begin

hide_const (open) UnivPoly.up_ring.coeff UnivPoly.up_ring.monom

text \<open>Countable complex root avoidance, HOL-Algebra carrier polynomial homomorphisms,
quotient root fields, and algebraic carrier extensions.\<close>

section \<open>Countable Complex Root Avoidance\<close>

definition coefficient_polynomials :: "complex set \<Rightarrow> complex poly set" where
  "coefficient_polynomials A = {p. set (coeffs p)\<subseteq>A}"
definition algebraic_root_locus :: "complex set \<Rightarrow> complex set" where
  "algebraic_root_locus A = (\<Union>p\<in>coefficient_polynomials A-{0}. {z. poly p z=0})"
lemma countable_coefficient_polynomials:
  assumes "countable A"
  shows "countable (coefficient_polynomials A)"
proof -
  have sub: "coefficient_polynomials A \<subseteq> Poly ` lists A"
  proof
    fix p assume "p\<in>coefficient_polynomials A"
    then have cp: "coeffs p\<in>lists A" by (auto simp: coefficient_polynomials_def in_lists_conv_set)
    show "p\<in>Poly ` lists A" by (rule image_eqI[where x="coeffs p"]) (use cp in auto)
  qed
  have cnt: "countable (Poly ` lists A)" using assms by simp
  show ?thesis by (rule countable_subset[OF sub cnt])
qed
lemma countable_algebraic_root_locus:
  assumes "countable A"
  shows "countable (algebraic_root_locus A)"
proof -
  have index: "countable (coefficient_polynomials A-{0})"
    using countable_coefficient_polynomials[OF assms] by simp
  have roots: "countable {z. poly p z=0}" if "p\<in>coefficient_polynomials A-{0}" for p
    by (rule countable_finite, rule poly_roots_finite) (use that in auto)
  show ?thesis unfolding algebraic_root_locus_def by (rule countable_UN[OF index roots])
qed
lemma exists_complex_avoiding_countable_coefficients:
  assumes cnt: "countable A"
  shows "\<exists>z::complex. \<forall>p::complex poly. p\<noteq>0 \<longrightarrow> set (coeffs p)\<subseteq>A \<longrightarrow> poly p z\<noteq>0"
proof -
  have count: "countable (algebraic_root_locus A)" by (rule countable_algebraic_root_locus[OF cnt])
  have ne: "algebraic_root_locus A\<noteq>UNIV"
    using count uncountable_UNIV_complex by auto
  obtain z where out: "z\<notin>algebraic_root_locus A" using ne by blast
  show ?thesis
    by (rule exI[of _ z])
       (use out in \<open>auto simp: algebraic_root_locus_def coefficient_polynomials_def\<close>)
qed
lemma coefficient_list_subset_of_all_coefficients:
  assumes "\<And>n. coeff p n\<in>A"
  shows "set (coeffs p)\<subseteq>A"
proof -
  have "range (coeff p)\<subseteq>A" using assms by auto
  then show ?thesis by (simp add: range_coeff)
qed
lemma exists_complex_avoiding_countable_field_coefficients:
  assumes "countable A"
  shows "\<exists>z::complex. \<forall>p::complex poly. p\<noteq>0 \<longrightarrow> (\<forall>n. coeff p n\<in>A) \<longrightarrow> poly p z\<noteq>0"
proof -
  obtain z where avoid: "\<forall>p::complex poly. p\<noteq>0 \<longrightarrow> set (coeffs p)\<subseteq>A \<longrightarrow> poly p z\<noteq>0"
    using exists_complex_avoiding_countable_coefficients[OF assms] by blast
  show ?thesis
  proof (rule exI[of _ z], intro allI impI)
    fix p::"complex poly" assume nz: "p\<noteq>0" and cs: "\<forall>n. coeff p n\<in>A"
    have sub: "set (coeffs p)\<subseteq>A"
      by (rule coefficient_list_subset_of_all_coefficients) (use cs in auto)
    show "poly p z\<noteq>0" using avoid[rule_format, OF nz sub] .
  qed
qed

section \<open>Carrier Field Records\<close>

definition carrier_type_ring :: "'a::field set \<Rightarrow> 'a ring" where
  "carrier_type_ring S = nc_type_ring \<lparr>carrier := S\<rparr>"

lemma carrier_type_ring_simps [simp]:
  "carrier (carrier_type_ring S) = S"
  "monoid.mult (carrier_type_ring S) = (*)"
  "monoid.one (carrier_type_ring S) = 1"
  "ring.add (carrier_type_ring S) = (+)"
  "ring.zero (carrier_type_ring S) = 0"
  by (simp_all add: carrier_type_ring_def nc_type_ring_def)

lemma carrier_type_ring_cring:
  assumes closed: "division_subring_on S"
  shows "cring (carrier_type_ring S)"
proof -
  have zero: "0 \<in> S" and one: "1 \<in> S"
    and neg: "\<And>x. x \<in> S \<Longrightarrow> -x \<in> S"
    and add: "\<And>x y. x \<in> S \<Longrightarrow> y \<in> S \<Longrightarrow> x+y \<in> S"
    and mul: "\<And>x y. x \<in> S \<Longrightarrow> y \<in> S \<Longrightarrow> x*y \<in> S"
    using closed unfolding division_subring_on_def by blast+
  have ainv: "\<exists>y\<in>S. y+x=0" if "x \<in> S" for x
    by (rule bexI[of _ "-x"]) (simp_all add: neg[OF that])
  show ?thesis
  proof (rule cringI)
    show "abelian_group (carrier_type_ring S)"
    proof (rule abelian_groupI)
      show "\<And>x y. x \<in> carrier (carrier_type_ring S) \<Longrightarrow> y \<in> carrier (carrier_type_ring S) \<Longrightarrow>
        ring.add (carrier_type_ring S) x y \<in> carrier (carrier_type_ring S)" by (simp add: add)
      show "ring.zero (carrier_type_ring S) \<in> carrier (carrier_type_ring S)"
        by (simp only: carrier_type_ring_simps zero)
      show "\<And>x y z. x \<in> carrier (carrier_type_ring S) \<Longrightarrow> y \<in> carrier (carrier_type_ring S) \<Longrightarrow>
        z \<in> carrier (carrier_type_ring S) \<Longrightarrow>
        ring.add (carrier_type_ring S) (ring.add (carrier_type_ring S) x y) z =
        ring.add (carrier_type_ring S) x (ring.add (carrier_type_ring S) y z)" by (simp add: add.assoc)
      show "\<And>x y. x \<in> carrier (carrier_type_ring S) \<Longrightarrow> y \<in> carrier (carrier_type_ring S) \<Longrightarrow>
        ring.add (carrier_type_ring S) x y = ring.add (carrier_type_ring S) y x" by (simp add: add.commute)
      show "\<And>x. x \<in> carrier (carrier_type_ring S) \<Longrightarrow>
        ring.add (carrier_type_ring S) (ring.zero (carrier_type_ring S)) x = x" by simp
      fix x assume xc: "x \<in> carrier (carrier_type_ring S)"
      have nx: "-x \<in> S" by (rule neg) (use xc in simp)
      show "\<exists>y\<in>carrier (carrier_type_ring S). ring.add (carrier_type_ring S) y x = ring.zero (carrier_type_ring S)"
        by (rule bexI[of _ "-x"]) (simp_all add: nx)
    qed
    show "comm_monoid (carrier_type_ring S)"
      by (rule comm_monoidI) (simp_all add: one mul mult.assoc mult.commute)
    show "\<And>x y z. x \<in> carrier (carrier_type_ring S) \<Longrightarrow>
      y \<in> carrier (carrier_type_ring S) \<Longrightarrow> z \<in> carrier (carrier_type_ring S) \<Longrightarrow>
      monoid.mult (carrier_type_ring S) (ring.add (carrier_type_ring S) x y) z =
      ring.add (carrier_type_ring S) (monoid.mult (carrier_type_ring S) x z) (monoid.mult (carrier_type_ring S) y z)"
      by (simp add: distrib_right)
  qed
qed

lemma carrier_type_ring_field:
  assumes closed: "division_subring_on S"
  shows "field (carrier_type_ring S)"
proof -
  interpret R: cring "carrier_type_ring S" by (rule carrier_type_ring_cring[OF closed])
  show ?thesis
  proof (rule R.cring_fieldI2)
    show "ring.zero (carrier_type_ring S) \<noteq> monoid.one (carrier_type_ring S)" by simp
    fix a assume ac: "a \<in> carrier (carrier_type_ring S)" and nz: "a \<noteq> ring.zero (carrier_type_ring S)"
    have ia: "inverse a \<in> S" using closed ac unfolding division_subring_on_def by auto
    show "\<exists>b\<in>carrier (carrier_type_ring S). monoid.mult (carrier_type_ring S) a b = monoid.one (carrier_type_ring S)"
      by (rule bexI[of _ "inverse a"]) (use ia nz in simp_all)
  qed
qed

lemma nc_type_ring_field:
  "field (nc_type_ring :: 'a::field ring)"
proof -
  have closed: "division_subring_on (UNIV::'a set)" by (simp add: division_subring_on_def)
  have eq: "carrier_type_ring (UNIV::'a set) = nc_type_ring"
    by (simp add: carrier_type_ring_def nc_type_ring_def)
  show ?thesis using carrier_type_ring_field[OF closed] by (simp only: eq)
qed

lemma carrier_type_ring_a_inv:
  assumes closed: "division_subring_on S" and a: "a \<in> S"
  shows "a_inv (carrier_type_ring S) a = -a"
proof -
  interpret R: field "carrier_type_ring S" by (rule carrier_type_ring_field[OF closed])
  have neg: "-a \<in> S" using closed a unfolding division_subring_on_def by blast
  show ?thesis by (rule R.minus_equality) (simp_all add: a neg)
qed

text \<open>The multiplicative inverse agreement is deliberately nonzero-only.
No value is specified for the record's choice inverse at zero.\<close>
lemma carrier_type_ring_m_inv_nonzero:
  assumes closed: "division_subring_on S" and a: "a \<in> S" and nz: "a \<noteq> 0"
  shows "m_inv (carrier_type_ring S) a = inverse a"
proof -
  interpret R: field "carrier_type_ring S" by (rule carrier_type_ring_field[OF closed])
  have ia: "inverse a \<in> S" using closed a unfolding division_subring_on_def by blast
  show ?thesis by (rule R.comm_inv_char) (simp_all add: a ia nz)
qed

lemma carrier_type_ring_nat_pow:
  "pow (carrier_type_ring S) a (n::nat) = a^n"
  by (induction n) (simp_all add: power_Suc2)

context dixmier_carrier_field_embedding
begin

lemma carrier_embedding_ring_hom:
  "f \<in> ring_hom (carrier_type_ring E) (nc_type_ring :: 'l ring)"
  by (rule ring_hom_memI)
     (simp_all add: nc_type_ring_def map_mult_on map_add_on map_one)
lemma carrier_embedding_ring_hom_ring:
  "ring_hom_ring (carrier_type_ring E) (nc_type_ring :: 'l ring) f"
  by (rule ring_hom_ringI2[OF field.is_ring[OF carrier_type_ring_field[OF carrier_closed]]
      nc_type_ring_is_ring carrier_embedding_ring_hom])
lemma carrier_embedding_record_injective:
  "inj_on f (carrier (carrier_type_ring E))"
  by (simp only: carrier_type_ring_simps injective_on)

end

section \<open>Carrier List Polynomials\<close>

lemma carrier_type_ring_subfield:
  assumes closed: "division_subring_on S"
  shows "subfield S (nc_type_ring :: 'a::field ring)"
proof -
  interpret K: field "nc_type_ring :: 'a ring" by (rule nc_type_ring_field)
  show ?thesis
  proof (rule K.subfield_iff(1))
    show "field ((nc_type_ring :: 'a ring) \<lparr>carrier := S\<rparr>)"
      using carrier_type_ring_field[OF closed] unfolding carrier_type_ring_def .
    show "S \<subseteq> carrier (nc_type_ring :: 'a ring)" by (simp add: nc_type_ring_def)
  qed
qed
lemma carrier_type_ring_subring:
  "division_subring_on S \<Longrightarrow> subring S (nc_type_ring :: 'a::field ring)"
  by (rule subfieldE(1)[OF carrier_type_ring_subfield])

lemma nc_type_ring_nat_pow:
  "pow (nc_type_ring :: 'a::field ring) a (n::nat) = a^n"
  by (induction n) (simp_all add: nc_type_ring_def power_Suc2)

text \<open>HOL-Algebra lists put the leading coefficient first. Class Poly
expects the constant coefficient first, so reversal is essential.\<close>
lemma nc_list_eval_poly:
  "ring.eval (nc_type_ring :: 'a::field ring) p x = poly (Poly (rev p)) x"
proof -
  interpret K: field "nc_type_ring :: 'a ring" by (rule nc_type_ring_field)
  have zero: "ring.zero (nc_type_ring :: 'a ring) = 0" by (simp add: nc_type_ring_def)
  have add: "ring.add (nc_type_ring :: 'a ring) = (+)" by (simp add: nc_type_ring_def)
  have mult: "monoid.mult (nc_type_ring :: 'a ring) = (*)" by (simp add: nc_type_ring_def)
  show ?thesis
    by (induction p)
       (simp_all add: K.eval.simps nc_type_ring_nat_pow zero add mult Poly_append poly_monom
           add.commute)
qed

lemma carrier_list_eval_poly:
  fixes S :: "'a::field set" and p :: "'a list" and x :: 'a
  assumes closed: "division_subring_on S"
  shows "ring.eval (carrier_type_ring S) p x = poly (Poly (rev p)) x"
proof -
  interpret K: field "nc_type_ring :: 'a::field ring" by (rule nc_type_ring_field)
  have eq: "ring.eval (carrier_type_ring S) = ring.eval (nc_type_ring :: 'a ring)"
    unfolding carrier_type_ring_def
    by (rule K.eval_consistent[OF carrier_type_ring_subring[OF closed]])
  show ?thesis by (simp only: eq nc_list_eval_poly)
qed

lemma coeffs_Poly_rev_normalized:
  assumes normalized: "p=[] \<or> hd p \<noteq> (0::'a::zero)"
  shows "Polynomial.coeffs (Poly (rev p)) = rev p"
proof -
  have nt: "no_trailing (HOL.eq 0) (rev p)"
    using normalized by (cases p) (auto simp: no_trailing_unfold)
  show ?thesis by (simp only: coeffs_Poly strip_while_idem[OF nt])
qed
lemma degree_Poly_rev_normalized:
  assumes "p=[] \<or> hd p \<noteq> (0::'a::zero)"
  shows "Polynomial.degree (Poly (rev p)) = length p - 1"
  by (simp only: Polynomial.degree_eq_length_coeffs coeffs_Poly_rev_normalized[OF assms] length_rev)
lemma Poly_rev_normalized_nonzero:
  assumes "p=[] \<or> hd p \<noteq> (0::'a::zero)" "p \<noteq> []"
  shows "Poly (rev p) \<noteq> 0"
proof
  assume z: "Poly (rev p) = 0"
  have "[] = rev p"
    using coeffs_Poly_rev_normalized[OF assms(1)] by (simp only: z coeffs_0_eq_Nil)
  then have "p=[]" by simp
  then show False using assms(2) by contradiction
qed

context dixmier_carrier_field_embedding
begin
lemma mapped_list_normalized:
  assumes coeff: "set p \<subseteq> E" and normalized: "p=[] \<or> hd p \<noteq> 0"
  shows "map f p=[] \<or> hd (map f p) \<noteq> 0"
proof (cases p)
  case Nil then show ?thesis by simp
next
  case (Cons a ps)
  have ae: "a \<in> E" using coeff Cons by simp
  have an: "a \<noteq> 0" using normalized Cons by simp
  have fn: "f a \<noteq> 0" using map_eq_zero_on[OF ae] an by simp
  show ?thesis using fn Cons by simp
qed
lemma mapped_list_poly_degree:
  assumes "set p \<subseteq> E" "p=[] \<or> hd p \<noteq> 0"
  shows "Polynomial.degree (Poly (rev (map f p))) = length p - 1"
  using degree_Poly_rev_normalized[OF mapped_list_normalized[OF assms]] by simp
lemma mapped_record_polynomial:
  assumes "Polynomials.polynomial (nc_type_ring :: 'k ring) E p"
  shows "Polynomials.polynomial (nc_type_ring :: 'l ring) UNIV (map f p)"
proof -
  have coeff: "set p \<subseteq> E" and norm: "p=[] \<or> hd p \<noteq> 0"
    using assms unfolding polynomial_def nc_type_ring_def by auto
  show ?thesis using mapped_list_normalized[OF coeff norm]
    unfolding polynomial_def nc_type_ring_def by auto
qed
end

section \<open>Mapped Complex Polynomial Root\<close>

text \<open>This result uses normalized nonconstancy, not mapped irreducibility.
No value of the embedding at an element outside E is constrained.\<close>
theorem mapped_nonconstant_complex_root:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex"
  assumes emb: "dixmier_carrier_field_embedding E f"
    and coeff: "set p \<subseteq> E"
    and normalized: "p=[] \<or> hd p \<noteq> 0"
    and positive_degree: "1 < length p"
  shows "\<exists>z::complex. ring.eval nc_type_ring (map f p) z = 0"
proof -
  interpret emb: dixmier_carrier_field_embedding E f by (rule emb)
  have deg: "0 < Polynomial.degree (Poly (rev (map f p)))"
    using positive_degree by (simp add: emb.mapped_list_poly_degree[OF coeff normalized])
  obtain z where root: "poly (Poly (rev (map f p))) z = 0"
    using alg_closed_imp_poly_has_root[OF deg] by blast
  have eval_zero: "ring.eval (nc_type_ring :: complex ring) (map f p) z = 0"
    by (simp only: nc_list_eval_poly root)
  show ?thesis by (rule exI[of _ z]) (rule eval_zero)
qed

corollary mapped_record_nonconstant_complex_root:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex"
  assumes emb: "dixmier_carrier_field_embedding E f"
    and p: "Polynomials.polynomial (nc_type_ring :: 'k ring) E p"
    and degree: "1 < length p"
  shows "\<exists>z::complex. ring.eval nc_type_ring (map f p) z = 0"
proof -
  have coeff: "set p \<subseteq> E" and norm: "p=[] \<or> hd p \<noteq> 0"
    using p unfolding polynomial_def nc_type_ring_def by auto
  show ?thesis by (rule mapped_nonconstant_complex_root[OF emb coeff norm degree])
qed

section \<open>Carrier Polynomial Hom\<close>

abbreviation carrier_polynomial_ring :: "'a::field set \<Rightarrow> 'a list ring" where
  "carrier_polynomial_ring E \<equiv> univ_poly (nc_type_ring :: 'a ring) E"
definition mapped_polynomial_eval :: "('k::field \<Rightarrow> 'l::field) \<Rightarrow> 'l \<Rightarrow> 'k list \<Rightarrow> 'l" where
  "mapped_polynomial_eval f z p = ring.eval nc_type_ring (map f p) z"

lemma nc_type_ring_scalar_operations [simp]:
  "ring.zero (nc_type_ring :: 'a::ring_1 ring) = 0"
  "monoid.one (nc_type_ring :: 'a ring) = 1"
  "ring.add (nc_type_ring :: 'a ring) = (+)"
  "monoid.mult (nc_type_ring :: 'a ring) = (*)"
  by (simp_all add: nc_type_ring_def)

context dixmier_carrier_field_embedding
begin

interpretation source_record: field "nc_type_ring :: 'k ring" by (rule nc_type_ring_field)
interpretation target_record: field "nc_type_ring :: 'l ring" by (rule nc_type_ring_field)
interpretation coefficient_hom: ring_hom_ring "carrier_type_ring E" "nc_type_ring :: 'l ring" f
  by (rule carrier_embedding_ring_hom_ring)

lemma source_carrier_subfield: "subfield E (nc_type_ring :: 'k ring)"
  by (rule carrier_type_ring_subfield[OF carrier_closed])
lemma source_carrier_subring: "subring E (nc_type_ring :: 'k ring)"
  by (rule carrier_type_ring_subring[OF carrier_closed])
lemma target_UNIV_subring: "subring UNIV (nc_type_ring :: 'l ring)"
  using target_record.carrier_is_subring by (simp only: nc_type_ring_def ring_record_simps)
lemma source_polynomial_cring: "cring (carrier_polynomial_ring E)"
  by (rule source_record.univ_poly_is_cring[OF source_carrier_subring])
lemma source_polynomial_ring: "ring (carrier_polynomial_ring E)"
  by (rule source_record.univ_poly_is_ring[OF source_carrier_subring])
lemma target_polynomial_ring: "ring (carrier_polynomial_ring (UNIV::'l set))"
  by (rule target_record.univ_poly_is_ring[OF target_UNIV_subring])

lemma source_polynomial_coefficients:
  "p \<in> carrier (carrier_polynomial_ring E) \<Longrightarrow> set p \<subseteq> E"
  unfolding univ_poly_def polynomial_def by auto
lemma mapped_poly_add:
  assumes p: "p \<in> carrier (carrier_polynomial_ring E)"
    and q: "q \<in> carrier (carrier_polynomial_ring E)"
  shows "map f (ring.poly_add nc_type_ring p q) = ring.poly_add nc_type_ring (map f p) (map f q)"
proof -
  have pe: "set p \<subseteq> E" by (rule source_polynomial_coefficients[OF p])
  have qe: "set q \<subseteq> E" by (rule source_polynomial_coefficients[OF q])
  have pc: "set p \<subseteq> carrier (carrier_type_ring E)" using pe by simp
  have qc: "set q \<subseteq> carrier (carrier_type_ring E)" using qe by simp
  have consistent: "ring.poly_add (carrier_type_ring E) = ring.poly_add (nc_type_ring :: 'k ring)"
    unfolding carrier_type_ring_def
      by (rule source_record.poly_add_consistent[OF source_carrier_subring])
  have h: "ring.normalize (nc_type_ring :: 'l ring) (map f (ring.poly_add nc_type_ring p q)) =
    ring.poly_add nc_type_ring (map f p) (map f q)"
    using coefficient_hom.poly_add_hom'[OF pc qc] by (simp only: consistent)
  have out:
    "Polynomials.polynomial (nc_type_ring :: 'l ring) UNIV (map f (ring.poly_add nc_type_ring p q))"
    by (rule mapped_record_polynomial)
       (rule source_record.poly_add_is_polynomial[OF source_carrier_subring pe qe])
  show ?thesis using h by (simp only: target_record.normalize_polynomial[OF out])
qed
lemma mapped_poly_mult:
  assumes p: "p \<in> carrier (carrier_polynomial_ring E)"
    and q: "q \<in> carrier (carrier_polynomial_ring E)"
  shows "map f (ring.poly_mult nc_type_ring p q) = ring.poly_mult nc_type_ring (map f p) (map f q)"
proof -
  have pe: "set p \<subseteq> E" by (rule source_polynomial_coefficients[OF p])
  have qe: "set q \<subseteq> E" by (rule source_polynomial_coefficients[OF q])
  have pc: "set p \<subseteq> carrier (carrier_type_ring E)" using pe by simp
  have qc: "set q \<subseteq> carrier (carrier_type_ring E)" using qe by simp
  have consistent: "ring.poly_mult (carrier_type_ring E) = ring.poly_mult (nc_type_ring :: 'k ring)"
    unfolding carrier_type_ring_def
      by (rule source_record.poly_mult_consistent[OF source_carrier_subring])
  have h: "ring.normalize (nc_type_ring :: 'l ring) (map f (ring.poly_mult nc_type_ring p q)) =
    ring.poly_mult nc_type_ring (map f p) (map f q)"
    using coefficient_hom.poly_mult_hom'[OF pc qc] by (simp only: consistent)
  have out:
    "Polynomials.polynomial (nc_type_ring :: 'l ring) UNIV (map f (ring.poly_mult nc_type_ring p q))"
    by (rule mapped_record_polynomial)
       (rule source_record.poly_mult_is_polynomial[OF source_carrier_subring pe qe])
  show ?thesis using h by (simp only: target_record.normalize_polynomial[OF out])
qed

lemma mapped_polynomial_ring_hom:
  "map f \<in> ring_hom (carrier_polynomial_ring E) (carrier_polynomial_ring (UNIV::'l set))"
proof (rule ring_hom_memI)
  fix p assume p: "p \<in> carrier (carrier_polynomial_ring E)"
  have "Polynomials.polynomial (nc_type_ring :: 'k ring) E p"
    using p by (simp only: univ_poly_carrier)
  then have "Polynomials.polynomial (nc_type_ring :: 'l ring) UNIV (map f p)"
    by (rule mapped_record_polynomial)
  then show "map f p \<in> carrier (carrier_polynomial_ring (UNIV::'l set))"
    by (simp only: univ_poly_carrier)
next
  show "\<And>p q. p \<in> carrier (carrier_polynomial_ring E) \<Longrightarrow> q \<in> carrier (carrier_polynomial_ring E) \<Longrightarrow>
    map f (monoid.mult (carrier_polynomial_ring E) p q) =
    monoid.mult (carrier_polynomial_ring (UNIV::'l set)) (map f p) (map f q)"
    by (simp only: univ_poly_mult mapped_poly_mult)
next
  show "\<And>p q. p \<in> carrier (carrier_polynomial_ring E) \<Longrightarrow> q \<in> carrier (carrier_polynomial_ring E) \<Longrightarrow>
    map f (ring.add (carrier_polynomial_ring E) p q) =
    ring.add (carrier_polynomial_ring (UNIV::'l set)) (map f p) (map f q)"
    by (simp only: univ_poly_add mapped_poly_add)
next
  show "map f (monoid.one (carrier_polynomial_ring E)) = monoid.one (carrier_polynomial_ring (UNIV::'l set))"
    by (simp add: univ_poly_one nc_type_ring_def map_one)
qed

lemma mapped_polynomial_eval_hom:
  "mapped_polynomial_eval f z \<in> ring_hom (carrier_polynomial_ring E) (nc_type_ring :: 'l ring)"
proof -
  have zc: "z \<in> carrier (nc_type_ring :: 'l ring)" by (simp add: nc_type_ring_def)
  interpret ev: ring_hom_ring "carrier_polynomial_ring (UNIV::'l set)" "nc_type_ring :: 'l ring"
      "\<lambda>p. ring.eval (nc_type_ring :: 'l ring) p z"
    by (rule target_record.eval_ring_hom[OF target_UNIV_subring zc])
  show ?thesis
    using ring_hom_trans[OF mapped_polynomial_ring_hom ev.homh]
    by (simp only: comp_def mapped_polynomial_eval_def[abs_def])
qed
lemma mapped_polynomial_eval_hom_ring:
  "ring_hom_ring (carrier_polynomial_ring E) (nc_type_ring :: 'l ring) (mapped_polynomial_eval f z)"
  by (rule ring_hom_ringI2[OF source_polynomial_ring nc_type_ring_is_ring mapped_polynomial_eval_hom])

lemma source_polynomial_const_member:
  assumes c: "c \<in> E"
  shows "ring.poly_of_const (nc_type_ring :: 'k ring) c \<in> carrier (carrier_polynomial_ring E)"
proof -
  have h: "ring.poly_of_const (nc_type_ring :: 'k ring) \<in>
    ring_hom (carrier_type_ring E) (carrier_polynomial_ring E)"
    using source_record.canonical_embedding_is_hom[OF source_carrier_subring]
    by (simp only: carrier_type_ring_def)
  show ?thesis by (rule ring_hom_closed[OF h]) (simp only: carrier_type_ring_simps c)
qed
lemma mapped_polynomial_eval_const:
  assumes "c \<in> E"
  shows "mapped_polynomial_eval f z (ring.poly_of_const (nc_type_ring :: 'k ring) c) = f c"
proof -
  have zero: "ring.zero (nc_type_ring :: 'k ring) = 0" by (simp add: nc_type_ring_def)
  show ?thesis unfolding mapped_polynomial_eval_def source_record.poly_of_const_def
    by (cases "c=0") (simp_all add: source_record.normalize.simps zero nc_list_eval_poly)
qed
lemma source_polynomial_variable_member:
  "[1,0] \<in> carrier (carrier_polynomial_ring E)"
  by (simp add: univ_poly_def polynomial_def nc_type_ring_def)
lemma mapped_polynomial_eval_variable:
  "mapped_polynomial_eval f z [1,0] = z"
  by (simp add: mapped_polynomial_eval_def nc_list_eval_poly map_one)

end

section \<open>Carrier Quotient Root\<close>

context dixmier_carrier_field_embedding
begin

lemma mapped_root_quotient_context:
  assumes p: "p \<in> carrier (carrier_polynomial_ring E)"
    and root: "mapped_polynomial_eval f z p = 0"
  shows "contained_ideal_quotient (carrier_polynomial_ring E) (nc_type_ring :: 'l ring)
    (mapped_polynomial_eval f z) (cgenideal (carrier_polynomial_ring E) p)"
proof -
  interpret U: cring "carrier_polynomial_ring E" by (rule source_polynomial_cring)
  interpret h: ring_hom_ring "carrier_polynomial_ring E" "nc_type_ring :: 'l ring" "mapped_polynomial_eval f z"
    by (rule mapped_polynomial_eval_hom_ring)
  have zero: "ring.zero (nc_type_ring :: 'l ring) = 0" by (simp add: nc_type_ring_def)
  have pi:
    "p \<in> a_kernel (carrier_polynomial_ring E) (nc_type_ring :: 'l ring) (mapped_polynomial_eval f z)"
    by (simp only: a_kernel_def' mem_Collect_eq p root zero simp_thms)
  have incl: "cgenideal (carrier_polynomial_ring E) p \<subseteq>
    a_kernel (carrier_polynomial_ring E) (nc_type_ring :: 'l ring) (mapped_polynomial_eval f z)"
    by (rule U.cgenideal_minimal[OF h.kernel_is_ideal pi])
  show ?thesis
    by (intro contained_ideal_quotient.intro mapped_polynomial_eval_hom_ring U.cgenideal_ideal[OF p]
        contained_ideal_quotient_axioms.intro incl)
qed

lemma mapped_root_quotient_hom:
  assumes "p \<in> carrier (carrier_polynomial_ring E)" "mapped_polynomial_eval f z p = 0"
  shows "ideal_quotient_lift (mapped_polynomial_eval f z) \<in>
    ring_hom (FactRing (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p)) (nc_type_ring :: 'l ring)"
  by (rule contained_ideal_quotient.quotient_lift_ring_hom[OF mapped_root_quotient_context[OF assms]])
lemma mapped_root_quotient_representative:
  assumes "p \<in> carrier (carrier_polynomial_ring E)" "mapped_polynomial_eval f z p = 0"
    "q \<in> carrier (carrier_polynomial_ring E)"
  shows "ideal_quotient_lift (mapped_polynomial_eval f z)
    (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p) q) = mapped_polynomial_eval f z q"
  by (rule contained_ideal_quotient.quotient_lift_mk[OF mapped_root_quotient_context[OF assms(1,2)] assms(3)])

lemma source_irreducible_quotient_field:
  assumes p: "p \<in> carrier (carrier_polynomial_ring E)"
    and irreducible: "Ring_Divisibility.ring_irreducible (carrier_polynomial_ring E) p"
  shows "field (FactRing (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p))"
  using domain.rupture_is_field_iff_pirreducible[OF field.axioms(1)[OF nc_type_ring_field] source_carrier_subfield p] irreducible
  by (simp only: rupture_def)
lemma mapped_root_quotient_injective:
  assumes p: "p \<in> carrier (carrier_polynomial_ring E)"
    and root: "mapped_polynomial_eval f z p = 0"
    and irreducible: "Ring_Divisibility.ring_irreducible (carrier_polynomial_ring E) p"
  shows "inj_on (ideal_quotient_lift (mapped_polynomial_eval f z))
    (carrier (FactRing (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p)))"
  by (rule non_trivial_field_hom_is_inj[OF mapped_root_quotient_hom[OF p root]
      source_irreducible_quotient_field[OF p irreducible] nc_type_ring_field])

lemma mapped_root_quotient_const:
  assumes p: "p \<in> carrier (carrier_polynomial_ring E)" and root: "mapped_polynomial_eval f z p = 0"
    and c: "c \<in> E"
  shows "ideal_quotient_lift (mapped_polynomial_eval f z)
    (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p)
      (ring.poly_of_const (nc_type_ring :: 'k ring) c)) = f c"
  by (simp only: mapped_root_quotient_representative[OF p root source_polynomial_const_member[OF c]]
      mapped_polynomial_eval_const[OF c])
lemma mapped_root_quotient_variable:
  assumes p: "p \<in> carrier (carrier_polynomial_ring E)" and root: "mapped_polynomial_eval f z p = 0"
  shows "ideal_quotient_lift (mapped_polynomial_eval f z)
    (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p) [1,0]) = z"
  by (simp only: mapped_root_quotient_representative[OF p root source_polynomial_variable_member]
      mapped_polynomial_eval_variable)

end

text \<open>Source irreducibility supplies a field quotient and positive degree.
The mapped polynomial only needs a root; its irreducibility is never required.\<close>
theorem exists_complex_polynomial_quotient_embedding:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex" and p :: "'k list"
  assumes emb: "dixmier_carrier_field_embedding E f"
    and p: "p \<in> carrier (carrier_polynomial_ring E)"
    and irreducible: "Ring_Divisibility.ring_irreducible (carrier_polynomial_ring E) p"
  shows "\<exists>z::complex. \<exists>H::'k list set \<Rightarrow> complex.
    H \<in> ring_hom (FactRing (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p)) nc_type_ring \<and>
    inj_on H (carrier (FactRing (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p))) \<and>
    (\<forall>q\<in>carrier (carrier_polynomial_ring E).
      H (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p) q) = mapped_polynomial_eval f z q) \<and>
    (\<forall>c\<in>E. H (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p)
      (ring.poly_of_const nc_type_ring c)) = f c) \<and>
    H (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p) [1,0]) = z"
proof -
  interpret emb: dixmier_carrier_field_embedding E f by (rule emb)
  have degree: "1 < length p"
    using ring.pirreducible_degree[OF nc_type_ring_is_ring emb.source_carrier_subfield p irreducible]
      by arith
  have poly: "Polynomials.polynomial (nc_type_ring :: 'k ring) E p"
    using p by (simp only: univ_poly_carrier)
  obtain z where z: "ring.eval (nc_type_ring :: complex ring) (map f p) z = 0"
    using mapped_record_nonconstant_complex_root[OF emb poly degree] by blast
  have root: "mapped_polynomial_eval f z p = 0" using z by (simp only: mapped_polynomial_eval_def)
  let ?H = "ideal_quotient_lift (mapped_polynomial_eval f z)"
  show ?thesis
  proof (rule exI[of _ z], rule exI[of _ ?H], intro conjI)
    show "?H \<in> ring_hom (FactRing (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p)) nc_type_ring"
      by (rule emb.mapped_root_quotient_hom[OF p root])
    show "inj_on ?H (carrier (FactRing (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p)))"
      by (rule emb.mapped_root_quotient_injective[OF p root irreducible])
    show "\<forall>q\<in>carrier (carrier_polynomial_ring E).
      ?H (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p) q) = mapped_polynomial_eval f z q"
      by (intro ballI emb.mapped_root_quotient_representative[OF p root])
    show "\<forall>c\<in>E. ?H (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p)
      (ring.poly_of_const nc_type_ring c)) = f c"
      by (intro ballI emb.mapped_root_quotient_const[OF p root])
    show "?H (a_r_coset (carrier_polynomial_ring E) (cgenideal (carrier_polynomial_ring E) p) [1,0]) = z"
      by (rule emb.mapped_root_quotient_variable[OF p root])
  qed
qed

section \<open>Carrier Record Converse\<close>

lemma carrier_type_ring_UNIV:
  "carrier_type_ring (UNIV::'a::field set) = nc_type_ring"
  by (simp add: carrier_type_ring_def nc_type_ring_def)
lemma nc_type_ring_a_inv:
  "a_inv (nc_type_ring :: 'a::field ring) a = -a"
proof -
  have closed: "division_subring_on (UNIV::'a set)" by (simp add: division_subring_on_def)
  show ?thesis using carrier_type_ring_a_inv[OF closed, of a]
    by (simp only: carrier_type_ring_UNIV UNIV_I)
qed
lemma nc_type_ring_m_inv_nonzero:
  "a \<noteq> (0::'a::field) \<Longrightarrow> m_inv (nc_type_ring :: 'a ring) a = inverse a"
proof -
  assume nz: "a \<noteq> 0"
  have closed: "division_subring_on (UNIV::'a set)" by (simp add: division_subring_on_def)
  show ?thesis using carrier_type_ring_m_inv_nonzero[OF closed UNIV_I nz]
    by (simp only: carrier_type_ring_UNIV)
qed

lemma subfield_division_subring_on:
  assumes sf: "subfield S (nc_type_ring :: 'a::field ring)"
  shows "division_subring_on S"
proof -
  interpret K: field "nc_type_ring :: 'a ring" by (rule nc_type_ring_field)
  have sr: "subring S (nc_type_ring :: 'a ring)" by (rule subfieldE(1)[OF sf])
  have zero: "0 \<in> S" using subringE(2)[OF sr] by simp
  have one: "1 \<in> S" using subringE(3)[OF sr] by simp
  have neg: "-a \<in> S" if "a \<in> S" for a
    using subringE(5)[OF sr that] by (simp only: nc_type_ring_a_inv)
  have mul: "a*b \<in> S" if "a \<in> S" "b \<in> S" for a b
    using subringE(6)[OF sr that] by simp
  have add: "a+b \<in> S" if "a \<in> S" "b \<in> S" for a b
    using subringE(7)[OF sr that] by simp
  have inv: "inverse a \<in> S" if a: "a \<in> S" for a
  proof (cases "a=0")
    case True then show ?thesis using zero by simp
  next
    case False
    have az: "a \<in> S - {ring.zero (nc_type_ring :: 'a ring)}" using a False by simp
    have "m_inv (nc_type_ring :: 'a ring) a \<in> S"
      using K.subfield_m_inv(1)[OF sf az] by (rule DiffD1)
    then show ?thesis by (simp only: nc_type_ring_m_inv_nonzero[OF False])
  qed
  show ?thesis unfolding division_subring_on_def
  proof (intro conjI)
    show "0 \<in> S" by (rule zero)
    show "1 \<in> S" by (rule one)
    show "\<forall>x\<in>S. -x \<in> S" by (intro ballI neg)
    show "\<forall>x\<in>S. inverse x \<in> S" by (intro ballI inv)
    show "\<forall>x\<in>S. \<forall>y\<in>S. x+y \<in> S \<and> x*y \<in> S" by (intro ballI conjI add mul)
  qed
qed
lemma division_subring_on_iff_subfield:
  "division_subring_on S \<longleftrightarrow> subfield S (nc_type_ring :: 'a::field ring)"
proof
  assume closed: "division_subring_on S"
  show "subfield S (nc_type_ring :: 'a ring)" by (rule carrier_type_ring_subfield[OF closed])
next
  assume sf: "subfield S (nc_type_ring :: 'a ring)"
  show "division_subring_on S" by (rule subfield_division_subring_on[OF sf])
qed

lemma carrier_embedding_of_record_hom:
  fixes S :: "'k::field set" and g :: "'k \<Rightarrow> 'l::field"
  assumes closed: "division_subring_on S"
    and hom: "g \<in> ring_hom (carrier_type_ring S) (nc_type_ring :: 'l ring)"
  shows "dixmier_carrier_field_embedding S g"
proof (rule dixmier_carrier_field_embedding.intro)
  show "division_subring_on S" by (rule closed)
  show "g 1=1" using ring_hom_one[OF hom] by simp
  show "\<And>a b. a \<in> S \<Longrightarrow> b \<in> S \<Longrightarrow> g(a+b)=g a+g b"
    using ring_hom_add[OF hom] by simp
  show "\<And>a b. a \<in> S \<Longrightarrow> b \<in> S \<Longrightarrow> g(a*b)=g a*g b"
    using ring_hom_mult[OF hom] by simp
  show "inj_on g S"
    using non_trivial_field_hom_is_inj[OF hom carrier_type_ring_field[OF closed] nc_type_ring_field]
      by simp
qed

lemma quotient_iso_transport_embedding:
  fixes A :: "'k::field set" and Q :: "'q ring" and e :: "'q \<Rightarrow> 'k" and H :: "'q \<Rightarrow> 'l::field"
  assumes qr: "ring Q" and closed: "division_subring_on A"
    and iso: "e \<in> ring_iso Q (carrier_type_ring A)"
    and hom: "H \<in> ring_hom Q (nc_type_ring :: 'l ring)"
  shows "dixmier_carrier_field_embedding A (H \<circ> inv_into (carrier Q) e)"
proof -
  have inverse_iso: "inv_into (carrier Q) e \<in> ring_iso (carrier_type_ring A) Q"
    by (rule ring_iso_set_sym[OF qr iso])
  have inverse_hom: "inv_into (carrier Q) e \<in> ring_hom (carrier_type_ring A) Q"
    using inverse_iso unfolding ring_iso_def by blast
  show ?thesis
    by (rule carrier_embedding_of_record_hom[OF closed ring_hom_trans[OF inverse_hom hom]])
qed
lemma quotient_iso_transport_representative:
  assumes iso: "e \<in> ring_iso Q R" and q: "q \<in> carrier Q"
  shows "(H \<circ> inv_into (carrier Q) e) (e q) = H q"
proof -
  have inj: "inj_on e (carrier Q)" by (rule bij_betw_imp_inj_on[OF ring_iso_memE(5)[OF iso]])
  show ?thesis by (simp only: comp_apply inv_into_f_f[OF inj q])
qed

section \<open>Algebraic Carrier Extension\<close>

lemma algebraic_simple_extension_division_closure:
  fixes E :: "'k::field set" and a :: 'k
  assumes closed: "division_subring_on E"
    and alg: "\<not> ring.transcendental (nc_type_ring :: 'k ring) E a"
  shows "ring.simple_extension (nc_type_ring :: 'k ring) E a = division_closure (insert a E)"
proof -
  interpret K: field "nc_type_ring :: 'k ring" by (rule nc_type_ring_field)
  let ?A = "ring.simple_extension (nc_type_ring :: 'k ring) E a"
  let ?D = "division_closure (insert a E)"
  have sf: "subfield E (nc_type_ring :: 'k ring)" by (rule carrier_type_ring_subfield[OF closed])
  have sr: "subring E (nc_type_ring :: 'k ring)" by (rule subfieldE(1)[OF sf])
  have ac: "a \<in> carrier (nc_type_ring :: 'k ring)" by (simp add: nc_type_ring_def)
  have asf: "subfield ?A (nc_type_ring :: 'k ring)"
    using K.simple_extension_is_subfield[unfolded over_def, OF sf ac] alg by blast
  have aclosed: "division_subring_on ?A" by (rule subfield_division_subring_on[OF asf])
  have ea: "E \<subseteq> ?A" by (rule K.simple_extension_incl[OF subfieldE(3)[OF sf] ac])
  have aa: "a \<in> ?A" by (rule K.simple_extension_mem[OF sr ac])
  have da: "?D \<subseteq> ?A" by (rule division_closure_least[OF aclosed]) (use ea aa in auto)
  have dclosed: "division_subring_on ?D" by (rule division_closure_is_division_subring)
  have dsr: "subring ?D (nc_type_ring :: 'k ring)" by (rule carrier_type_ring_subring[OF dclosed])
  have ed: "E \<subseteq> ?D" using division_closure_contains[of "insert a E"] by blast
  have ad: "a \<in> ?D" by (rule division_closure_generator) simp
  have "?A \<subseteq> ?D" by (rule K.simple_extension_subring_incl[OF dsr ed ad])
  then show ?thesis by (rule subset_antisym[OF _ da])
qed

lemma nc_list_eval_const:
  "ring.eval (nc_type_ring :: 'k::field ring) (ring.poly_of_const nc_type_ring c) a = c"
proof -
  interpret K: field "nc_type_ring :: 'k ring" by (rule nc_type_ring_field)
  show ?thesis unfolding K.poly_of_const_def
    by (cases "c=0") (simp_all add: K.normalize.simps nc_list_eval_poly)
qed
lemma nc_list_eval_variable:
  "ring.eval (nc_type_ring :: 'k::field ring) [1,0] a = a"
  by (simp add: nc_list_eval_poly)

text \<open>The explicit source evaluation isomorphism is retained. Its inverse
is composed with the quotient-root embedding, so agreement on coefficients is
proved rather than inferred from an anonymous field isomorphism.\<close>
theorem algebraic_carrier_extension_with_representatives:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex" and a :: 'k
  assumes emb: "dixmier_carrier_field_embedding E f"
    and alg: "\<not> ring.transcendental (nc_type_ring :: 'k ring) E a"
  shows "\<exists>z::complex. \<exists>g::'k \<Rightarrow> complex.
    dixmier_carrier_field_embedding (division_closure (insert a E)) g \<and>
    (\<forall>c\<in>E. g c = f c) \<and> g a = z \<and>
    (\<forall>q\<in>carrier (carrier_polynomial_ring E).
      g (ring.eval (nc_type_ring :: 'k ring) q a) = mapped_polynomial_eval f z q)"
proof -
  interpret emb: dixmier_carrier_field_embedding E f by (rule emb)
  interpret K: field "nc_type_ring :: 'k ring" by (rule nc_type_ring_field)
  let ?U = "carrier_polynomial_ring E"
  let ?p = "ring.Irr (nc_type_ring :: 'k ring) E a"
  let ?I = "cgenideal ?U ?p"
  let ?Q = "FactRing ?U ?I"
  let ?A = "ring.simple_extension (nc_type_ring :: 'k ring) E a"
  let ?ev = "\<lambda>q. ring.eval (nc_type_ring :: 'k ring) q a"
  let ?e = "\<lambda>C. the_elem (?ev ` C)"
  have sf: "subfield E (nc_type_ring :: 'k ring)" by (rule emb.source_carrier_subfield)
  have sr: "subring E (nc_type_ring :: 'k ring)" by (rule subfieldE(1)[OF sf])
  have ac: "a \<in> carrier (nc_type_ring :: 'k ring)" by (simp add: nc_type_ring_def)
  have pm: "?p \<in> carrier ?U" by (rule K.IrrE(1)[unfolded over_def, OF sf ac alg])
  have irr: "Ring_Divisibility.ring_irreducible ?U ?p"
    by (rule K.IrrE(2)[unfolded over_def, OF sf ac alg])
  have ker: "a_kernel ?U (nc_type_ring :: 'k ring) ?ev = ?I"
    by (rule K.Irr_generates_ker[unfolded over_def, OF sf ac alg])
  interpret ev: ring_hom_ring ?U "nc_type_ring :: 'k ring" ?ev
    by (rule K.eval_ring_hom[OF sr ac])
  have img: "?A = ?ev ` carrier ?U"
    by (rule K.simple_extension_as_eval_img[OF subfieldE(3)[OF sf] ac])
  have iso: "?e \<in> ring_iso ?Q (carrier_type_ring ?A)"
    using ev.FactRing_iso_set_aux
    by (simp only: ker img[symmetric] carrier_type_ring_def)
  have erep: "?e (a_r_coset ?U ?I q) = ?ev q" if "q \<in> carrier ?U" for q
    using ev.the_elem_simp[OF that] by (simp only: ker)
  have qfield: "field ?Q" by (rule emb.source_irreducible_quotient_field[OF pm irr])
  have qr: "ring ?Q" by (rule field.is_ring[OF qfield])
  have acl: "division_subring_on ?A"
    using K.simple_extension_is_subfield[unfolded over_def, OF sf ac] alg
    by (intro subfield_division_subring_on) blast
  have closure: "?A = division_closure (insert a E)"
    by (rule algebraic_simple_extension_division_closure[OF emb.carrier_closed alg])
  obtain z :: complex and H :: "'k list set \<Rightarrow> complex" where
    hh: "H \<in> ring_hom ?Q (nc_type_ring :: complex ring)"
    and hrep: "\<forall>q\<in>carrier ?U. H (a_r_coset ?U ?I q) = mapped_polynomial_eval f z q"
    using exists_complex_polynomial_quotient_embedding[OF emb pm irr] by blast
  let ?g = "H \<circ> inv_into (carrier ?Q) ?e"
  have ga: "dixmier_carrier_field_embedding ?A ?g"
    by (rule quotient_iso_transport_embedding[OF qr acl iso hh])
  have gc: "dixmier_carrier_field_embedding (division_closure (insert a E)) ?g"
    using ga by (simp only: closure)
  have representative: "?g (?ev q) = mapped_polynomial_eval f z q" if qm: "q \<in> carrier ?U" for q
  proof -
    have coset: "a_r_coset ?U ?I q \<in> carrier ?Q"
      using qm by (auto simp: FactRing_def A_RCOSETS_def')
    have "?g (?ev q) = ?g (?e (a_r_coset ?U ?I q))" by (simp only: erep[OF qm])
    also have "... = H (a_r_coset ?U ?I q)"
      by (rule quotient_iso_transport_representative[OF iso coset])
    also have "... = mapped_polynomial_eval f z q" by (rule hrep[rule_format, OF qm])
    finally show ?thesis .
  qed
  have agrees: "?g c = f c" if ce: "c \<in> E" for c
  proof -
    have cm: "ring.poly_of_const (nc_type_ring :: 'k ring) c \<in> carrier ?U"
      by (rule emb.source_polynomial_const_member[OF ce])
    have "?g c = ?g (?ev (ring.poly_of_const (nc_type_ring :: 'k ring) c))"
      by (simp only: nc_list_eval_const)
    also have "... = mapped_polynomial_eval f z (ring.poly_of_const (nc_type_ring :: 'k ring) c)"
      by (rule representative[OF cm])
    also have "... = f c" by (rule emb.mapped_polynomial_eval_const[OF ce])
    finally show ?thesis .
  qed
  have generator: "?g a = z"
  proof -
    have "?g a = ?g (?ev [1,0])" by (simp only: nc_list_eval_variable)
    also have "... = mapped_polynomial_eval f z [1,0]"
      by (rule representative[OF emb.source_polynomial_variable_member])
    also have "... = z" by (rule emb.mapped_polynomial_eval_variable)
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule exI[of _ z], rule exI[of _ ?g], intro conjI)
    show "dixmier_carrier_field_embedding (division_closure (insert a E)) ?g" by (rule gc)
    show "\<forall>c\<in>E. ?g c = f c" by (intro ballI agrees)
    show "?g a=z" by (rule generator)
    show "\<forall>q\<in>carrier ?U. ?g (?ev q) = mapped_polynomial_eval f z q"
      by (intro ballI representative)
  qed
qed

corollary algebraic_carrier_embedding_extension:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex" and a :: 'k
  assumes "dixmier_carrier_field_embedding E f"
    "\<not> ring.transcendental (nc_type_ring :: 'k ring) E a"
  shows "\<exists>g::'k \<Rightarrow> complex. dixmier_carrier_field_embedding (division_closure (insert a E)) g \<and>
    (\<forall>c\<in>E. g c = f c)"
  using algebraic_carrier_extension_with_representatives[OF assms] by blast

section \<open>Carrier Transcendental Point\<close>

theorem exists_injective_mapped_polynomial_evaluation:
  fixes E :: "'k::field set" and f :: "'k \<Rightarrow> complex"
  assumes emb: "dixmier_carrier_field_embedding E f" and count: "countable E"
  shows "\<exists>z::complex.
    (\<forall>q\<in>carrier (carrier_polynomial_ring E). q \<noteq> [] \<longrightarrow> mapped_polynomial_eval f z q \<noteq> 0) \<and>
    inj_on (mapped_polynomial_eval f z) (carrier (carrier_polynomial_ring E))"
proof -
  interpret emb: dixmier_carrier_field_embedding E f by (rule emb)
  have image_count: "countable (f ` E)" using count by simp
  obtain z where avoid: "\<forall>p::complex poly. p \<noteq> 0 \<longrightarrow> set (coeffs p) \<subseteq> f ` E \<longrightarrow> poly p z \<noteq> 0"
    using exists_complex_avoiding_countable_coefficients[OF image_count] by blast
  have nonzero: "mapped_polynomial_eval f z q \<noteq> 0"
    if qm: "q \<in> carrier (carrier_polynomial_ring E)" and qnz: "q \<noteq> []" for q
  proof -
    have coeff: "set q \<subseteq> E" by (rule emb.source_polynomial_coefficients[OF qm])
    have normal: "q=[] \<or> hd q \<noteq> 0"
      using qm by (auto simp: univ_poly_def polynomial_def)
    have mapped_normal: "map f q=[] \<or> hd (map f q) \<noteq> 0"
      by (rule emb.mapped_list_normalized[OF coeff normal])
    have mapped_nonempty: "map f q \<noteq> []" using qnz by simp
    have pnz: "Poly (rev (map f q)) \<noteq> 0"
      by (rule Poly_rev_normalized_nonzero[OF mapped_normal mapped_nonempty])
    have cs: "set (coeffs (Poly (rev (map f q)))) \<subseteq> f ` E"
      by (simp only: coeffs_Poly_rev_normalized[OF mapped_normal] set_rev set_map)
         (rule image_mono[OF coeff])
    have "poly (Poly (rev (map f q))) z \<noteq> 0" by (rule avoid[rule_format, OF pnz cs])
    then show ?thesis by (simp only: mapped_polynomial_eval_def nc_list_eval_poly simp_thms)
  qed
  let ?U = "carrier_polynomial_ring E"
  let ?h = "mapped_polynomial_eval f z"
  interpret ev: ring_hom_ring ?U "nc_type_ring :: complex ring" ?h
    by (rule emb.mapped_polynomial_eval_hom_ring)
  have hzero: "?h []=0" by (simp add: mapped_polynomial_eval_def nc_list_eval_poly)
  have empty_member: "[] \<in> carrier ?U" by (rule univ_poly_zero_closed)
  have kernel: "a_kernel ?U (nc_type_ring :: complex ring) ?h = {[]}"
  proof (rule Set.set_eqI, rule iffI)
    fix q :: "'k list" assume qk: "q \<in> a_kernel ?U (nc_type_ring :: complex ring) ?h"
    have props: "q \<in> carrier ?U \<and> ?h q=0"
      using qk by (simp only: a_kernel_def' mem_Collect_eq nc_type_ring_scalar_operations)
    have qm: "q \<in> carrier ?U" by (rule conjunct1[OF props])
    have qzero: "?h q=0" by (rule conjunct2[OF props])
    have "q=[]" using nonzero[OF qm] qzero by blast
    then show "q \<in> {[]}" by simp
  next
    fix q :: "'k list" assume "q \<in> {[]}"
    then have "q=[]" by simp
    then show "q \<in> a_kernel ?U (nc_type_ring :: complex ring) ?h"
      by (simp only: a_kernel_def' mem_Collect_eq empty_member hzero nc_type_ring_scalar_operations
          simp_thms)
  qed
  have inj: "inj_on ?h (carrier ?U)"
    by (rule ev.trivial_ker_imp_inj) (simp only: kernel univ_poly_zero)
  show ?thesis
  proof (rule exI[of _ z], intro conjI)
    show "\<forall>q\<in>carrier ?U. q \<noteq> [] \<longrightarrow> ?h q \<noteq> 0"
    proof (intro ballI impI)
      fix q :: "'k list" assume qm: "q \<in> carrier ?U" and qnz: "q \<noteq> []"
      show "?h q \<noteq> 0" by (rule nonzero[OF qm qnz])
    qed
    show "inj_on ?h (carrier ?U)" by (rule inj)
  qed
qed

end
