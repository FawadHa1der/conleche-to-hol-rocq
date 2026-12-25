(** Compute head expansion by dynamic programming. Summaries store
    the number of delta/beta pairs and the word left on the argument.
    A neutral head stops all expansion, even through a caller. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable NeutralRead.
From Joint Require SpineInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition summary := (nat * word)%type.
Definition zero : summary := (0,[]).
Fixpoint plan (ds:list summary) (w:word) : summary :=
  match w with
  | []=>zero
  | i::u=>let '(d,r):=nth i ds zero in
    match r with
    | []=>let '(e,s):=plan ds u in (d+e,s)
    | _::_=>(d,r++u)
    end
  end.
Definition charge (ds:list summary) i (o:option word) : summary :=
  match o with
  | None=>(0,[i])
  | Some w=>let '(d,r):=plan ds w in (S d,r)
  end.
Fixpoint costs (xs:rows) : list summary :=
  match xs with
  | []=>[]
  | o::ys=>let ds:=costs ys in ds++[charge ds (length ys) o]
  end.
Lemma size xs : length (costs xs)=length xs.
Proof. induction xs;[reflexivity|]. cbn [costs length]. rewrite length_app,IHxs. cbn;lia. Qed.

Section Table.
Variables (ns:list name) (a:Arrows.tree) (env:environment).
Inductive path : word -> nat -> word -> Prop :=
| empty : path [] 0 []
| halt i w : find_decl (at_name ns i) env=Some (ax ns a i) -> path (i::w) 0 (i::w)
| unfold_head i w u d r :
  find_decl (at_name ns i) env=Some (node ns a i u) ->
  Forall (SpineInfer.found env) (edges ns a u) ->
  path (u++w) d r -> path (i::w) (S d) r.

Lemma join w d r u e s : path w d r -> path u e s ->
  match r with
  | []=>path (w++u) (d+e) s
  | _::_=>path (w++u) d (r++u)
  end.
Proof.
  intros p q. induction p as [|i w hit|i w v d r hit ok prev ih].
  - exact q.
  - exact (halt (w++u) hit).
  - destruct r;cbn [List.app Nat.add] in *;eapply unfold_head;[exact hit|exact ok|rewrite app_assoc;exact ih|
      exact hit|exact ok|rewrite app_assoc;exact ih].
Qed.
Definition works (ds:list summary) := forall i,i<length ds ->
  path [i] (fst (nth i ds zero)) (snd (nth i ds zero)).
Lemma combine ds w : works ds -> below (length ds) w ->
  path w (fst (plan ds w)) (snd (plan ds w)).
Proof.
  intro sound. induction 1 as [|i u lt _ ih];[apply empty|].
  pose proof (join (sound i lt) ih) as one.
  cbn [plan]. destruct (nth i ds zero) as [d [|j v]],(plan ds u);exact one.
Qed.
Lemma prefix xs : visible ns a env xs -> works (costs xs).
Proof.
  induction xs as [|o ys ih];[intros _ i lt;inversion lt|].
  intros [vis ok]. specialize (ih vis).
  intros i lt. rewrite size in lt. cbn [length] in lt. cbn [costs].
  destruct (Nat.eq_dec i (length ys)) as [->|earlier].
  - rewrite app_nth2,size,Nat.sub_diag by (rewrite size;lia).
    destruct o as [w|];[|apply halt;exact ok].
    destruct ok as [small hit].
    pose proof (@combine (costs ys) w ih ltac:(now rewrite size)) as step.
    cbn [nth charge]. destruct (plan (costs ys) w) as [d r].
    eapply unfold_head;[exact hit|exact (@found ns a env ys w vis small)|].
    rewrite app_nil_r. exact step.
  - rewrite app_nth1 by (rewrite size;lia). apply ih. rewrite size;lia.
Qed.
Theorem exact xs w d r : accept ns a env=Some xs -> below (length xs) w ->
  plan (costs xs) w=(d,r) -> path w d r.
Proof.
  intros read small eq. apply slice in read as (_ & _ & vis).
  pose proof (@combine (costs xs) w (prefix vis) ltac:(now rewrite size)) as ok.
  rewrite eq in ok. exact ok.
Qed.
End Table.
Print Assumptions size.
Print Assumptions join.
Print Assumptions combine.
Print Assumptions prefix.
Print Assumptions exact.
