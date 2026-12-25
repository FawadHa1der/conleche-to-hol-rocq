(** Depth fees for the actual list of forwarding steps. A final step
    releasing a local expression need not rebuild another named call. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax.
From Peel Require Strip.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint high env (ds:list name) :=
  match ds with
  | []=>0
  | n::t=>Nat.max (Strip.depth env n+2) (high env t)
  end.
Definition prior env ds:=high env (removelast ds).
Definition final_depth env (ds:list name) :=
  match rev ds with []=>0 | n::_=>Strip.depth env n end.

Lemma shorter env n m ds :
  prior env (n::m::ds)=Nat.max (Strip.depth env n+2) (prior env (m::ds)).
Proof. reflexivity. Qed.

Lemma final_more env n m ds :
  final_depth env (n::m::ds)=final_depth env (m::ds).
Proof.
  unfold final_depth. cbn [rev]. destruct (rev ds);reflexivity.
Qed.

Lemma high_iff env ds f :
  high env ds<=f <-> forall n,In n ds -> Strip.depth env n+2<=f.
Proof.
  induction ds as [|n ds ih].
  - cbn. split;[contradiction|lia].
  - cbn [high In]. rewrite Nat.max_lub_iff,ih. split.
    + intros [bound all] m [<-|hit];[exact bound|exact (all _ hit)].
    + intro all. split;[apply all;now left|intros m hit;apply all;now right].
Qed.

Print Assumptions shorter.
Print Assumptions final_more.
Print Assumptions high_iff.
