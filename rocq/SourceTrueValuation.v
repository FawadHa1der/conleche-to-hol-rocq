(** The computed read-back valuation is admitted with the trivial
    predicate once its actual context and finite ownership are known.
    No fitted-index or recursive-call membership is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SourceFrame NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeOwners SourceNodeAdmissible
  SourceNodeValuation SourceNodeOwnerFrame SourceNodeFrameTie SourceNodeHolePosition SourceNodeStackPositions
  SourceVariableBindings SourceStackBindings StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrueValuation.
Import BlockPositivity NestedPositivity OpenTyping.
Definition Geometry ctx ns owner prog:Prop:=forall i h,nth_error(rev prog)i=Some h->
  0<owner i /\owner i<=length ns /\In h(SourceNodeOwners.group ctx(SourceNodeOwners.entry ns(owner i))) /\
  (exists middle,skipn(length prog-i)prog=middle++SourcePosTree.ancestor(SourceNodeOwners.entry ns(owner i))).
Lemma empty:forall ctx ns owner,Geometry ctx ns owner[].
Proof. intros ctx ns owner[|i]h found;discriminate. Qed.
Theorem ancestor:forall ops env ctx ns par,
  Forall(SourceNodeRuns.Runs ops env ctx)ns->SourceNodeOwners.ParentPtrs ns par->
  forall b,0<b->b<=length ns->Geometry ctx ns(SourceNodeOwners.owner ns par b)(SourcePosTree.ancestor(SourceNodeOwners.entry ns b)).
Proof.
  intros ops env ctx ns par runs parents b positive bound i h selected.
  destruct(SourceNodeOwners.found ops env ctx ns par runs parents(S b)b ltac:(lia)positive bound i h selected)
    as[pos[limit[member[height[before[extra suffix]]]]]].
  unfold SourceNodeOwners.owner;split;[exact pos|split;[exact limit|split;[exact member|]]].
  set(t:=SourceNodeOwners.entry ns(SourceNodeOwners.ownerFuel ns par(S b)b i))in *.
  assert(suffix':exists prefix,SourcePosTree.ancestor(SourceNodeOwners.entry ns b)=prefix++SourcePosTree.ancestor t).
  { exists(extra++rev(SourceNodeOwners.group ctx t));rewrite <-app_assoc;exact suffix. }
  destruct(SourceNodeHolePosition.owner_suffix NestHole _ _ i h selected before suffix')as[more[mid[equal size]]].
  exists mid;rewrite equal,length_app;cbn[length].
  replace(length more+S(length(mid++SourcePosTree.ancestor t))-i)
    with(S(length more))by lia.
  rewrite skipn_app,skipn_all2 by lia.
  replace(S(length more)-length more)with 1 by lia;reflexivity.
Qed.
Theorem group:forall ctx ns par b,0<b->b<=length ns->
  Geometry ctx ns(SourceNodeOwners.owner ns par b)(SourcePosTree.ancestor(SourceNodeOwners.entry ns b))->
  Geometry ctx ns(fun i=>if i<?length(SourcePosTree.ancestor(SourceNodeOwners.entry ns b))then SourceNodeOwners.owner ns par b i else b)
    (rev(SourceNodeOwners.group ctx(SourceNodeOwners.entry ns b))++SourcePosTree.ancestor(SourceNodeOwners.entry ns b)).
Proof.
  intros ctx ns par b positive bound old i h selected.
  rewrite rev_app_distr,rev_involutive in selected.
  destruct(i<?length(SourcePosTree.ancestor(SourceNodeOwners.entry ns b)))eqn:test.
  - apply Nat.ltb_lt in test;rewrite nth_error_app1 in selected by(rewrite length_rev;exact test).
    destruct(old i h selected)as[pos[limit[member[middle suffix]]]].
    split;[exact pos|split;[exact limit|split;[exact member|exists middle]]].
    rewrite SourceNodeStackPositions.inherited_suffix by lia;exact suffix.
  - apply Nat.ltb_ge in test;rewrite nth_error_app2,length_rev in selected by(rewrite length_rev;exact test).
    split;[exact positive|split;[exact bound|split;[exact(nth_error_In _ _ selected)|]]].
    apply SourceNodeStackPositions.new_suffix;exact test.
Qed.
Section Valuation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(cval:Name->(Name->nat)->V)(env:Env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ops:BlockInstall.BlockInstallation.CheckerOps)(ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis runs:Forall(SourceNodeRuns.Runs ops env ctx)ns.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis count:ctxNumParams ctx<=length xs.
Theorem checked:forall owner prog,Geometry ctx ns owner prog->
  Sat cval env phi(SourceVariableBindings.ContextOf(SourceStackBindings.vars ctx root prog))
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog)->
  SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root owner(fun _ _ _ _=>True)prog
    (SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog).
Proof.
  intros owner prog geometry sat;constructor;[exact sat|intros i outside;reflexivity| |].
  - intros m member is size y element;split;[intros;exact I|intros;exact element].
  - intros i h selected;destruct(geometry i h selected)as[pos[bound[member[middle suffix]]]].
    split;[exact pos|]. split;[exact bound|]. split;[exact member|].
    split;[exists middle;exact suffix|]. split.
    + set(t:=SourceNodeOwners.entry ns(owner i));fold t in suffix.
      assert(listed:In t ns)by(exact(SourceNodeOwners.entry_in ns _ pos bound)).
      assert(ancestor:exists prefix,prog=prefix++SourcePosTree.ancestor t).
      { exists(firstn(length prog-i)prog++middle);rewrite <-app_assoc,<-suffix;symmetry;apply firstn_skipn. }
      pose proof(SourceNodeOwnerFrame.reading C M H TupleExt cval env ctx phi base xs ops t prog h
        (proj1(Forall_forall _ _)runs t listed)count ancestor member(frames t listed))as equal.
      rewrite(SourceNodeFrameTie.lower_frame C M H TupleExt cval env ctx phi base xs prog count)in equal.
      unfold SourceNodeAdmissible.keyFrame;rewrite(SourceNodeAdmissible.frame_positive C M H cval env ctx ns phi base xs _ pos);exact equal.
    + intros is size y element;split;[intros;exact I|intros;exact element].
Qed.
End Valuation.
End SourceTrueValuation.
Print Assumptions SourceTrueValuation.checked.
