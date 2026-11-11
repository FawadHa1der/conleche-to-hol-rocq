(** Actual nested keys are checked in the prefix ending at their active
    hole boundary. Exact source bindings and satisfying contexts restrict
    to that prefix, and closed readings agree after dropping the later
    semantic slots. Annotation scope is retained explicitly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatTeleAcc FieldInvariants SourceFrame
  SourceVariableBindings SourceOpenBindings OpenCanonicalContext NestedHoleRelation.
Import ListNotations.
Unset Implicit Arguments.
Module NestedContextPrefix.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping SourceFrame SourceVariableBindings.
Theorem known:forall vars hi e,Known vars e->WScoped hi e->Known(firstn hi vars)e.
Proof.
  intros vars hi e known scoped i ty member;pose proof(leaf_scoped e hi i ty scoped member)as[bound annot].
  rewrite nth_error_firstn;assert(test:(i<?hi)=true)by(apply Nat.ltb_lt;exact bound);rewrite test;exact(known i ty member).
Qed.
Theorem bindings:forall vars hi,SourceOpenBindings.Bound vars->SourceOpenBindings.Bound(firstn hi vars).
Proof.
  intros vars hi bound i e found.
  assert(small:i<hi).
  { assert(i<length(firstn hi vars))by(apply nth_error_Some;rewrite found;discriminate).
    rewrite length_firstn in H;lia. }
  rewrite nth_error_firstn in found;assert(test:(i<?hi)=true)by(apply Nat.ltb_lt;exact small);rewrite test in found.
  destruct(bound i e found)as[ty[entry[frame visible]]];exists ty;split;[exact entry|split;[exact frame|]].
  apply known;[exact visible|apply(wscoped_mono ty i hi);[lia|exact(proj1 frame)]].
Qed.
Theorem frame:forall e d hi,Frame d e->WScoped hi e->Frame hi e.
Proof. intros e d hi[old[bounded leaves]]scoped;exact(conj scoped(conj bounded leaves)). Qed.
Theorem read:forall e d hi,hi<=d->WScoped hi e->bvarBound e=0->
  readAt d e=liftN(d-hi)0(readAt hi e).
Proof.
  intros e d hi bound scoped closed;unfold readAt;replace d with(hi+(d-hi))at 1 by lia.
  apply closeN_add;[apply wscoped_range;exact scoped|lia].
Qed.
Section Contexts.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem sat_drop:forall before gamma rho,Sat cval env phi(before++gamma)rho->
  Sat cval env phi gamma(fun i=>rho(i+length before)).
Proof.
  induction before as[|a before ih];intros gamma rho sat.
  - cbn[length];apply(proj1(@Sat_ext V ST cval env phi gamma rho(fun i=>rho(i+0))
      ltac:(intro i;change(rho i=rho(i+0));f_equal;lia)));exact sat.
  - pose proof(ih gamma(shiftE 1 0 rho)(proj1 sat))as tail.
    apply(proj1(@Sat_ext V ST cval env phi gamma(fun i=>shiftE 1 0 rho(i+length before))(fun i=>rho(i+length(a::before)))
      ltac:(intro i;change(rho(i+length before+1)=rho(i+S(length before)));f_equal;lia)));exact tail.
Qed.
Theorem satisfied:forall vars hi rho,hi<=length vars->Sat cval env phi(ContextOf vars)rho->
  Sat cval env phi(ContextOf(firstn hi vars))(fun i=>rho(i+(length vars-hi))).
Proof.
  intros vars hi rho bound sat.
  assert(context:ContextOf vars=
    rev(FlatTelescopeAccessibility.readFields hi(map fvarTypeD(skipn hi vars)))++ContextOf(firstn hi vars)).
  { pose proof(OpenCanonicalContext.context_append(firstn hi vars)(skipn hi vars))as equal.
    rewrite firstn_skipn,length_firstn,Nat.min_l in equal by exact bound;exact equal. }
  rewrite context in sat;pose proof(sat_drop _ _ rho sat)as dropped.
  rewrite length_rev,ConstructorFieldInvariants.readFields_length,length_map,length_skipn in dropped;exact dropped.
Qed.
Theorem value:forall e d hi rho,hi<=d->WScoped hi e->bvarBound e=0->
  interp cval env phi rho(readAt d e)=interp cval env phi(fun i=>rho(i+(d-hi)))(readAt hi e).
Proof. intros e d hi rho bound scoped closed;rewrite(read e d hi bound scoped closed),interp_liftN;reflexivity. Qed.
Theorem denoted:forall e d hi rho,hi<=d->WScoped hi e->bvarBound e=0->
  WellDenoted cval env phi rho(readAt d e)<->WellDenoted cval env phi(fun i=>rho(i+(d-hi)))(readAt hi e).
Proof. intros e d hi rho bound scoped closed;rewrite(read e d hi bound scoped closed),WellDenoted_liftN;reflexivity. Qed.
End Contexts.
End NestedContextPrefix.
Print Assumptions NestedContextPrefix.satisfied.
