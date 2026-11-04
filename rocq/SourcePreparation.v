(** Full source prepareD/preparePrelude: the stream's own prelude records
    move first, absent prelude records are synthesized, then the exact
    ground closure/key reorder runs. Receipts and record preservation are
    proved for this implementation, not for the legacy prepend frontend. *)
From Stdlib Require Import Lists.List Bool.Bool Sorting.Permutation micromega.Lia.
From ConLeche Require Import Syntax SourcePrepareFront SourceHoistTargets SourceHoistSort.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePreparation.
Definition hoist ds:=let target:=SourceHoistTargets.targets ds in
  if SourceHoistTargets.empty target then(ds,[])else SourceHoistSort.applyHoist ds target.
Record Prepared:=mkPrepared{declarations:list Declaration;synthesised:nat;hoisted:list Name}.
Definition prepareD pre ds:=let '(front,rest):=SourcePrepareFront.front pre ds in
  let '(decls,moved):=hoist(front++rest)in mkPrepared decls(length decls-length ds)moved.
Definition prepare pre ds:=declarations(prepareD pre ds).
Theorem hoist_permutation : forall ds,Permutation(fst(hoist ds))ds.
Proof.
  intro ds;unfold hoist;destruct(SourceHoistTargets.empty(SourceHoistTargets.targets ds));
    [apply Permutation_refl|apply SourceHoistSort.permutation].
Qed.
Theorem hoist_identity : forall ds,SourceHoistTargets.empty(SourceHoistTargets.targets ds)=true ->hoist ds=(ds,[]).
Proof. intros ds h;unfold hoist;rewrite h;reflexivity. Qed.
Theorem shape : forall pre ds,exists extra,Forall(fun d=>In d pre)extra /\
  Permutation(prepare pre ds)(ds++extra) /\synthesised(prepareD pre ds)=length extra.
Proof.
  intros pre ds;destruct(SourcePrepareFront.front_shape pre ds)as[extra[he hp]].
  unfold prepare,prepareD;destruct(SourcePrepareFront.front pre ds)as[front rest]eqn:hfront;cbn[fst snd]in hp.
  pose proof(hoist_permutation(front++rest))as hh;destruct(hoist(front++rest))as[out moved]eqn:hhoist;
    cbn[fst declarations synthesised]in *.
  exists extra;split;[exact he|split;[eapply Permutation_trans;eassumption|]].
  apply Permutation_length in hh,hp;rewrite(length_app front rest)in hh,hp;rewrite(length_app ds extra)in hp;lia.
Qed.
Theorem keeps : forall pre ds d,In d ds ->In d(prepare pre ds).
Proof.
  intros pre ds d hi;destruct(shape pre ds)as[extra[he[hp hc]]].
  eapply Permutation_in;[apply Permutation_sym;exact hp|apply in_or_app;left;exact hi].
Qed.
Theorem closed_property : forall(P:Declaration->Prop)pre ds,Forall P pre ->Forall P ds ->Forall P(prepare pre ds).
Proof.
  intros P pre ds hpre hds;destruct(shape pre ds)as[extra[he[hp hc]]].
  apply(Permutation_Forall(Permutation_sym hp));apply Forall_app;split;[exact hds|].
  eapply Forall_impl;[|exact he];intros d hd;exact(proj1(Forall_forall P pre)hpre d hd).
Qed.
End SourcePreparation.
Print Assumptions SourcePreparation.shape.
Print Assumptions SourcePreparation.keeps.
