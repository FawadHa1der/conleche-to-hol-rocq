(** The accepted Iff recursor type, instantiated at Prop, forces every
    inhabited Iff to relate equal proposition sets. Its rules need not be
    inspected: the installed constructor/recursor membership suffices. *)
From ConLeche Require Import SetTheory SourceOfReduceModel.
Unset Implicit Arguments.
Module SourcePropextValues.
Section Values.
Context{V:Type} `{ST:SetTheory V}.
Variables(Iff intro recursor:V).
Definition iffType A B:=app(app Iff A)B.
Definition introValue A B f g:=app(app(app(app intro A)B)f)g.
Definition arrow A B:=piV A(fun _=>B).
Definition introType:=piV(typeU 0)(fun A=>piV(typeU 0)(fun B=>
  piV(arrow A B)(fun _=>piV(arrow B A)(fun _=>iffType A B)))).
Definition minorType A B motive:=piV(arrow A B)(fun f=>piV(arrow B A)(fun g=>app motive(introValue A B f g))).
Definition recursorType:=piV(typeU 0)(fun A=>piV(typeU 0)(fun B=>
  piV(piV(iffType A B)(fun _=>typeU 0))(fun motive=>
    piV(minorType A B motive)(fun _=>piV(iffType A B)(fun h=>app motive h))))).
Definition propextType:=piV(typeU 0)(fun A=>piV(typeU 0)(fun B=>piV(iffType A B)(fun _=>eqv A B))).
Hypothesis intro_typed:intro ∈ˢ introType.
Hypothesis recursor_typed:recursor ∈ˢ recursorType.
Lemma intro_member : forall A B f g,A ∈ˢ typeU 0 ->B ∈ˢ typeU 0 ->
  f ∈ˢ arrow A B ->g ∈ˢ arrow B A ->introValue A B f g ∈ˢ iffType A B.
Proof.
  intros A B f g hA hB hf hg;unfold introType in intro_typed;unfold introValue.
  exact(app_mem_piV(app_mem_piV(app_mem_piV(app_mem_piV intro_typed hA)hB)hf)hg).
Qed.
Lemma maps_equal : forall A B f g,A ∈ˢ typeU 0 ->B ∈ˢ typeU 0 ->
  f ∈ˢ arrow A B ->g ∈ˢ arrow B A ->A=B.
Proof.
  intros A B f g hA hB hf hg;apply ext;intro x;split;intro hx.
  - pose proof(app_mem_piV hf hx)as hb.
    rewrite(eq_pt_of_mem_univ_zero hA hx),<-(eq_pt_of_mem_univ_zero hB hb);exact hb.
  - pose proof(app_mem_piV hg hx)as ha.
    rewrite(eq_pt_of_mem_univ_zero hB hx),<-(eq_pt_of_mem_univ_zero hA ha);exact ha.
Qed.
Theorem equality : forall A B h,A ∈ˢ typeU 0 ->B ∈ˢ typeU 0 ->h ∈ˢ iffType A B ->A=B.
Proof.
  intros A B h hA hB hh.
  set(motive:=lamV(iffType A B)(fun _=>eqv A B)).
  assert(hm:motive ∈ˢ piV(iffType A B)(fun _=>typeU 0)).
  { apply lamV_mem;[intros;apply truthVal_mem_univ_zero|intros;apply IsTy_typeU]. }
  set(minor:=lamV(arrow A B)(fun f=>lamV(arrow B A)(fun g=>pt))).
  assert(hminor:minor ∈ˢ minorType A B motive).
  { unfold minor,minorType;apply lamV_mem;[intros f hf|intros;apply IsTy_piV].
    apply lamV_mem;intros g hg;unfold motive;rewrite(@app_lamV V ST _ _ _ (intro_member A B f g hA hB hf hg)).
    - rewrite(maps_equal A B f g hA hB hf hg);apply pt_mem_eqv_refl.
    - left;apply truthVal_mem_univ_zero. }
  unfold recursorType in recursor_typed.
  pose proof(app_mem_piV(app_mem_piV(app_mem_piV(app_mem_piV(app_mem_piV recursor_typed hA)hB)hm)hminor)hh)as ht.
  unfold motive in ht;rewrite(@app_lamV V ST _ _ _ hh)in ht;exact(proj2(proj1(mem_eqv_iff _ _ _)ht)).
Qed.
Theorem propext_member : pt ∈ˢ propextType.
Proof.
  unfold propextType;apply SourceOfReduceModel.point_pi;[intros A hA|intros;apply IsTy_piV].
  apply SourceOfReduceModel.point_pi;[intros B hB|intros;apply IsTy_piV].
  apply SourceOfReduceModel.point_pi;[intros h hh;rewrite(equality A B h hA hB hh);apply pt_mem_eqv_refl|].
  intros;left;apply truthVal_mem_univ_zero.
Qed.
End Values.
End SourcePropextValues.
Print Assumptions SourcePropextValues.propext_member.
