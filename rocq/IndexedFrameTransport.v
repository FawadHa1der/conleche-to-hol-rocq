(** Pointwise equality of candidate frames preserves the exact indexed
    fit accessibility predicate, without function-space extensionality. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Tuple HoleMono IndexedCtor IndexedCtorAccess.
Unset Implicit Arguments.
Module IndexedFrameTransport.
Section Frames.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat)
  (w k:nat)(indexLevel:nat->nat)(indices:nat->V)
  (frame frame':(nat->V)->nat->V)(fields results:nat->list(list Expr)).
Hypothesis frames:forall X,frame X=frame' X.
Lemma fits:forall X m idx j fs xs,
  IndexedConstructorAccess.FitsAt C M H cval env phi indexLevel frame fields results X m idx j fs xs<->
  IndexedConstructorAccess.FitsAt C M H cval env phi indexLevel frame' fields results X m idx j fs xs.
Proof. intros;unfold IndexedConstructorAccess.FitsAt;rewrite frames;reflexivity. Qed.
Theorem accessible:forall bound,
  IndexedConstructorAccess.FitAcc C M H cval env phi w k indexLevel indices frame' fields results bound->
  IndexedConstructorAccess.FitAcc C M H cval env phi w k indexLevel indices frame fields results bound.
Proof.
  intros bound acc X hx m idx j fs xs hm hi fit.
  destruct(acc X hx m idx j fs xs hm hi(proj1(fits X m idx j fs xs)fit))as[B[g[hb[hg keep]]]].
  exists B,g;split;[exact hb|split;[exact hg|]].
  intros Y hy support;apply(proj2(fits Y m idx j fs xs));exact(keep Y hy support).
Qed.
End Frames.
End IndexedFrameTransport.
Print Assumptions IndexedFrameTransport.accessible.
