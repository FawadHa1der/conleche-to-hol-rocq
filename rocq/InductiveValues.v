(** Actual curried former and constructor values over the derived LFP.
    Application computes to the source tagged constructor payload; value
    membership follows from the constructed carrier, including Prop squash
    with independently typed index tuples. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  BlockParts SpineModel HoleMono HoleFrame IndexedCtor.
Import ListNotations.
Unset Implicit Arguments.
Module InductiveValues.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Module IC:=IndexedConstructors.
Module T:=Tuples.
Module F:=Families.
Section Derived.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Fixpoint piFields rho fs (leaf:(nat->V)->V):V:=match fs with
  |[]=>leaf rho
  |f::fs=>piV(interp cval env phi rho f)(fun x=>piFields(push x rho)fs leaf)end.
Lemma piFields_isTy:forall fs rho leaf,
  (forall xs,HM.SpineFit cval env phi rho fs xs->IsTy(leaf(HM.consList xs rho)))->IsTy(piFields rho fs leaf).
Proof. intros[|f fs]rho leaf ht;[exact(ht[]I)|apply IsTy_piV]. Qed.
Theorem holeFam_mem_piFields:forall fs rho leaf g,
  (forall xs,HM.SpineFit cval env phi rho fs xs->g xs ∈ leaf(HM.consList xs rho))->
  (forall xs,HM.SpineFit cval env phi rho fs xs->IsTy(leaf(HM.consList xs rho)))->
  HF.holeFam C M H cval env phi rho fs g ∈ piFields rho fs leaf.
Proof.
  induction fs as[|f fs ih];intros rho leaf g hm ht;[exact(hm[]I)|].
  cbn[HF.holeFam piFields];apply(@lamV_mem V ST).
  - intros x hx;apply ih;intros xs hxs;[apply(hm(x::xs))|apply(ht(x::xs))];split;assumption.
  - intros x hx;apply piFields_isTy;intros xs hxs;apply(ht(x::xs));split;assumption.
Qed.
Lemma piFields_interp:forall fs rho e,
  piFields rho fs(fun s=>interp cval env phi s e)=interp cval env phi rho(InductiveBlocks.mkPis fs e).
Proof.
  induction fs as[|f fs ih];intros rho e;[reflexivity|].
  cbn[piFields InductiveBlocks.mkPis interp];apply piV_congr;intros x hx;apply ih.
Qed.
Lemma holeFam_mem_type:forall fs rho e g,
  WellDenoted cval env phi rho(InductiveBlocks.mkPis fs e)->
  (forall xs,HM.SpineFit cval env phi rho fs xs->g xs ∈ interp cval env phi(HM.consList xs rho)e)->
  HF.holeFam C M H cval env phi rho fs g ∈ interp cval env phi rho(InductiveBlocks.mkPis fs e).
Proof.
  induction fs as[|f fs ih];intros rho e g hw hm;[exact(hm[]I)|].
  cbn[HF.holeFam InductiveBlocks.mkPis interp];apply(@lamV_mem V ST).
  - intros x hx;apply ih;[exact(proj1(proj2(proj2 hw))x hx)|intros xs hxs;apply(hm(x::xs));split;assumption].
  - exact(proj2(proj2(proj2 hw))).
Qed.
Theorem formerValue_mem:forall w k u ids params x,
  T.InTupleSpace C M w k(HF.indices C M H cval env phi u ids params)x -> forall m,m<k ->
  HF.holeVal C M H cval env phi u ids params x m ∈ piFields params(ids m)(fun _=>typeU w).
Proof.
  intros w k u ids params x hx m hm;unfold HF.holeVal;apply holeFam_mem_piFields.
  - intros xs hf;apply(F.strictU_subset_typeU C M H);eapply(F.famSpace_app C M H);[exact(hx m hm)|].
    apply(HF.indices_fit C M H cval env phi u ids params m xs hf).
  - intros;apply IsTy_typeU.
Qed.
Variables(w k:nat)(iw:nat->nat)(indices:nat->V)(frame:(nat->V)->nat->V)(fields results:nat->list(list Expr)).
Local Abbreviation op:=(IC.operator C M H cval env phi w iw indices frame fields results).
Local Abbreviation carrier:=(IC.carrier C M H cval env phi w k iw indices frame fields results).
Definition constructorValue m j:=HF.holeFam C M H cval env phi(frame carrier)(nth j(fields m)[])(fun xs=>IC.injection C M w j xs).
Definition constructorType m j:=piFields(frame carrier)(nth j(fields m)[])
  (fun rho=>P.app C M(carrier m)(IC.indexValue C M H cval env phi(iw m)rho(nth j(results m)[]))).
Theorem constructorValue_app:forall m j xs,
  HM.SpineFit cval env phi(frame carrier)(nth j(fields m)[])xs ->
  SpineModel.apps(constructorValue m j)xs=IC.injection C M w j xs.
Proof. intros m j xs hf;apply(HF.holeFam_app C M H cval env phi _ _ _ _ hf). Qed.
Theorem constructorValue_mem:
  (exists l,T.IsClosedTuple C M w k indices op l)->T.MonoTuple C M w k indices op->T.MapsTuple C M w k indices op->
  forall m j,m<k->j<length(fields m)->
  (forall xs,HM.SpineFit cval env phi(frame carrier)(nth j(fields m)[])xs ->
    IC.indexValue C M H cval env phi(iw m)(HM.consList xs(frame carrier))(nth j(results m)[]) ∈ indices m)->
  constructorValue m j ∈ constructorType m j.
Proof.
  intros hc hm hmaps m j hmk hj hidx;unfold constructorValue,constructorType;apply holeFam_mem_piFields.
  - intros xs hf;eapply(IC.constructor_mem_carrier C M H cval env phi w k iw indices frame fields results hc hm hmaps m _ j (nth j(fields m)[])xs).
    + exact hmk.
    + apply hidx;exact hf.
    + apply nth_error_nth';exact hj.
    + exact hf.
    + reflexivity.
  - intros xs hf;apply(@IsTy_of_mem_typeU V ST w);apply(F.strictU_subset_typeU C M H).
    eapply(F.famSpace_app C M H);[apply(T.lfpTuple_mem C M H);exact hmk|apply hidx;exact hf].
Qed.
End Derived.
End InductiveValues.
Print Assumptions InductiveValues.formerValue_mem.
Print Assumptions InductiveValues.constructorValue_mem.
