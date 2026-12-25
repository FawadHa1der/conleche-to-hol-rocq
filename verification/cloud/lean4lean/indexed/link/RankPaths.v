(** A decreasing dependency rank rules out infinite forwarding. The
    argument uses a local bound for the current word. It needs no
    rank bound on the whole name space and does not limit the total
    number of expansions to the rank. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax.
From Front Require Import HeadScan HeadStep HeadPath HeadPump HeadDecide HeadDecision.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition decreases env (rank:name->nat) :=
  forall n u,read env n=Some (Forward u) ->
  forall x,In x u -> rank x<rank n.

Definition closed env :=
  forall n u,read env n=Some (Forward u) ->
  forall x,In x u -> find_decl x env<>None.

Definition finishes env w := exists ds r,path env w ds r /\ final env r.

Lemma append env left right :
  finishes env left -> finishes env right -> finishes env (left++right).
Proof.
  intros (ds & [|n t] & run & done) (es & v & next & last).
  - exists (ds++es),v. split;[|exact last].
    exact (chain (@suffix env left ds [] right run) next).
  - exists ds,((n::t)++right). split;[now apply suffix|exact done].
Qed.

Lemma bounded env rank : decreases env rank ->
  forall k w,(forall x,In x w -> rank x < k) -> finishes env w.
Proof.
  intro dec. induction k as [|k ih];intro w.
  - destruct w as [|n w];intro bound.
    + exists [],[]. split;[constructor|exact I].
    + specialize (bound n (or_introl eq_refl)). lia.
  - induction w as [|n t rest];intro bound.
    + exists [],[]. split;[constructor|exact I].
    + destruct (read env n) as [[| |u]|] eqn:get.
      1,2,4: exists [],(n::t);split;[constructor|cbn [final];now rewrite get].
      assert (small:forall x,In x u -> rank x < k).
      { intros x inside. pose proof (dec n u get x inside).
        specialize (bound n (or_introl eq_refl)). lia. }
      destruct (append (ih u small) (rest (fun x m=>bound x (or_intror m))))
        as (ds & r & run & done).
      exists (n::ds),r. split;[eapply move;eassumption|assumption].
Qed.

Theorem finite env rank w : decreases env rank ->
  exists ds r,decide env w=Some (ds,r).
Proof.
  intro dec. assert (small:exists k,forall x,In x w -> rank x<k).
  { induction w as [|n t [k ih]].
    - exists 0. intros x [].
    - exists (S (Nat.max (rank n) k)). intros x [<-|m];[lia|specialize (ih _ m);lia]. }
  destruct small as [k small]. destruct (@bounded env rank dec k w small) as (ds & r & ok).
  exists ds,r. now apply finite_iff.
Qed.

(** Even in a cyclic table, closure alone suffices to show that a
    missing name in the final suffix had to occur in the query. *)
Theorem origin env w ds r : closed env -> path env w ds r ->
  forall x,In x (ds++r) -> find_decl x env=None -> In x w.
Proof.
  intros ok run. induction run as [w|n t u ds r get sub ih];intros x m absent.
  - exact m.
  - destruct m as [<-|m];[now left|]. right.
    destruct (in_app_or _ _ _ (ih x m absent)) as [inside|endp].
    + contradiction (ok n u get x inside absent).
    + exact endp.
Qed.

Theorem known env w ds r : closed env -> decide env w=Some (ds,r) ->
  (forall x,In x w -> find_decl x env<>None) ->
  forall x,In x (ds++r) -> find_decl x env<>None.
Proof.
  intros ok hit all x m absent. apply finite_iff in hit as [run _].
  exact (all x (origin ok run x m absent) absent).
Qed.

Theorem endpoint env w ds n t : closed env -> decide env w=Some (ds,n::t) ->
  (forall x,In x w -> find_decl x env<>None) ->
  read env n=Some Terminal \/ read env n=None.
Proof.
  intros ok hit all. pose proof (@known env w ds (n::t) ok hit all n ltac:(apply in_or_app;right;now left)) as old.
  apply finite_iff in hit as [_ last]. cbn [final] in last.
  destruct (read env n) as [[| |u]|] eqn:get;[|now left|contradiction|now right].
  contradiction (old (@absent env n get)).
Qed.

(** This compares only the result of head expansion. Continuing
    weak-head evaluation on an exposed argument can observe more. *)
Theorem preserve env w ds r : closed env -> decide env w=Some (ds,r) ->
  (forall x,In x w -> find_decl x env<>None) ->
  forall other,(forall x d,find_decl x env=Some d -> find_decl x other=Some d) ->
  decide other w=Some (ds,r).
Proof.
  intros ok hit all other keep. apply (@HeadDecision.local env w ds r hit other).
  intros x m. assert (member:In x (ds++r)).
  { apply in_or_app. apply in_app_or in m as [m1|m2];[now left|right].
    destruct r as [|n t];[contradiction|]. destruct m2 as [<-|[]]. now left. }
  pose proof (@known env w ds r ok hit all x member) as present.
  unfold read. destruct (find_decl x env) as [d|] eqn:get;[now rewrite (keep x d get)|contradiction].
Qed.

Print Assumptions append.
Print Assumptions bounded.
Print Assumptions finite.
Print Assumptions origin.
Print Assumptions known.
Print Assumptions endpoint.
Print Assumptions preserve.
