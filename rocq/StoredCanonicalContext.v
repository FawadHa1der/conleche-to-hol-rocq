(** Every candidate tuple satisfies the canonical parameter/member-hole
    context stored by LfpCtorReads. This discharges its contextual domain
    readings from constructed former signatures and actual parameter
    satisfaction; no constructor-domain conclusion is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  HoleMono Tuple StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredCanonicalHole.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCanonicalContext.
Section Context.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem telescope:forall xs types gamma rho,length xs=length types->Sat cval env phi gamma rho->
  (forall i,i<length xs->
    let base:=HoleMonotonicity.consList(firstn i xs)rho in
    let ty:=nth i types(ESort LZero)in
    WellDenoted cval env phi base ty /\IsTy(interp cval env phi base ty) /\
      nth i xs pt ∈ˢ interp cval env phi base ty)->
  Sat cval env phi(rev types++gamma)(HoleMonotonicity.consList xs rho).
Proof.
  induction xs as[|x xs IH];intros[|ty types]gamma rho count satisfied checked;try discriminate.
  - exact satisfied.
  - cbn[length]in count.
    destruct(checked 0 ltac:(cbn;lia))as[wd[typed member]].
    assert(next:Sat cval env phi(ty::gamma)(push x rho)).
    { apply Sat_cons;exact(conj satisfied(conj wd(conj typed member))). }
    cbn[HoleMonotonicity.consList rev];rewrite <-app_assoc;cbn[List.app].
    apply IH;[lia|exact next|intros i bound].
    exact(checked(S i)ltac:(cbn;lia)).
Qed.
End Context.
Section Candidate.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem satisfied:forall np types,StoredConstructorReading.HoleTypes datum env np types->forall psi base ps X,
  length(StoredLfpDatum.params datum psi)=np->length ps=np->
  StoredLfpDatum.ParameterSat C M H datum psi(HoleMonotonicity.consList ps base)->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi(HoleMonotonicity.consList ps base))X->
  Sat(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (rev(StoredLfpDatum.params datum psi++types))
    (StoredLfpDatum.frame C M H datum psi(HoleMonotonicity.consList ps base)X).
Proof.
  intros np types holes psi base ps X count size parameters candidate.
  unfold StoredLfpDatum.frame;rewrite rev_app_distr;apply telescope.
  - rewrite length_map,length_seq;exact(eq_sym(proj1 holes)).
  - exact parameters.
  - intros i bound;rewrite length_map,length_seq in bound.
    set(vals:=map(StoredLfpDatum.holeValue C M H datum psi(HoleMonotonicity.consList ps base)X)(seq 0(StoredLfpDatum.members datum))).
    assert(prefix:length(firstn i vals)=i)by(unfold vals;rewrite firstn_length,length_map,length_seq;lia).
    pose proof(StoredCanonicalHole.selected C M H env cval datum clause signature syntax np types holes i bound psi base ps X
      (firstn i vals)count size prefix parameters candidate)as[wd[typed member]].
    split;[exact wd|split;[exact typed|]].
    assert(selected:nth_error vals i=Some(StoredLfpDatum.holeValue C M H datum psi(HoleMonotonicity.consList ps base)X i)).
    { unfold vals;rewrite nth_error_map,nth_error_seq.
      assert(test:(i<?StoredLfpDatum.members datum)=true)by(apply Nat.ltb_lt;exact bound);rewrite test;reflexivity. }
    pose proof(nth_error_nth _ _ pt selected)as equal;fold vals;rewrite equal;exact member.
Qed.
End Candidate.
End StoredCanonicalContext.
Print Assumptions StoredCanonicalContext.satisfied.
