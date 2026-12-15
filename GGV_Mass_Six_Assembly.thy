theory GGV_Mass_Six_Assembly
  imports GGV_Companion_Theory One_Sided_Global_Affine Positive_Diagonal_Map
    Polynomial_Cut_Common_Geometry GGV_Corner_Degree_Exclusions
    Horizontal_Negative_Complex Carrier_Complex_Embedding
begin

text \<open>Assembly of all six GGV inputs and the complete Dixmier mass-six generation
theorem over arbitrary characteristic-zero fields.\<close>

section \<open>GGV Inputs Proved\<close>

lemma ggvInputs_of_degree_bound:
 assumes degree:
   "\<And>P Q::complex poly_operator. is_counterexample_pair P Q \<Longrightarrow> 15<gcd(total_degree P)(total_degree Q)"
 shows GGVInputs
proof -
 have grades: GGVGradesInput using ggv_grades_opposite_proved by (simp only: GGVGradesInput_def)
 have companion: GGVCompanionInput using ggv_companion_proved by (simp only: GGVCompanionInput_def)
 have cases: GGVCaseSplitInput unfolding GGVCaseSplitInput_def
   by (rule ggv_caseSplit_of_companion_degree_fields[OF ggv_companion_proved];
       rule degree; assumption)
 have bound: GGVDegreeBoundInput using degree by (auto simp: GGVDegreeBoundInput_def)
 have cut: GGVCutCornerInput unfolding GGVCutCornerInput_def
  by (intro allI impI; rule ggv_cut_corner_proved; assumption)
 have corner: GGVPolynomialCornerInput using ggv_polynomial_corner_proved
   by (simp only: GGVPolynomialCornerInput_def)
 show ?thesis using grades companion cases bound cut corner unfolding GGVInputs_def by blast
qed

lemma ggvInputs_proved: GGVInputs
 by (rule ggvInputs_of_degree_bound; rule ggv_degree_bound_proved; assumption)

section \<open>Mass Six Generation Proved\<close>

theorem massSixGeneration_complex:
 fixes P Q::"complex poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and comm: "op_comp Q P-op_comp P Q=id" and mass: "weyl_mass P\<le>6"
 shows "op_adjoin {P,Q}=weyl_algebra"
 by (rule massSixGeneration_complex_of_GGV[OF ggvInputs_proved P Q comm mass])

lemma massSixGeneration_of_GGV:
 fixes P Q::"'k::field_char_0 poly_operator"
 assumes inputs: GGVInputs and P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and comm: "op_comp Q P-op_comp P Q=id" and mass: "weyl_mass P\<le>6"
 shows "op_adjoin {P,Q}=weyl_algebra"
 by (rule mass_six_generation_from_complex[OF massSixGeneration_complex_of_GGV[OF inputs] P Q comm mass])

lemma massSixGeneration_of_degree_bound:
 fixes P Q::"'k::field_char_0 poly_operator"
 assumes degree:
   "\<And>R S::complex poly_operator. is_counterexample_pair R S \<Longrightarrow> 15<gcd(total_degree R)(total_degree S)"
 and P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and comm: "op_comp Q P-op_comp P Q=id" and mass: "weyl_mass P\<le>6"
 shows "op_adjoin {P,Q}=weyl_algebra"
 by (rule massSixGeneration_of_GGV[OF ggvInputs_of_degree_bound[OF degree] P Q comm mass])

theorem massSixGeneration:
 fixes P Q::"'k::field_char_0 poly_operator"
 assumes P: "P\<in>weyl_algebra" and Q: "Q\<in>weyl_algebra"
 and comm: "op_comp Q P-op_comp P Q=id" and mass: "weyl_mass P\<le>6"
 shows "op_adjoin {P,Q}=weyl_algebra"
 by (rule massSixGeneration_of_degree_bound[OF ggv_degree_bound_proved P Q comm mass])

end
