(** Read the public submission stream in admission order. We retain
    the safety tag check even though LeanPort's environment has a
    different representation after admission. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData ComposeTable
  MotiveDeclHistory StreamRead StreamReadTable.
From Joint Require ComposeCert ComposeAdmit ComposePublic ComposeInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint decode (rs:list input_decl) : option environment :=
  match rs with
  | []=>Some []
  | InputDefinition h n ps ty e InputSafe :: xs=>
      option_map (cons (entry (definition h) n ps ty e)) (decode xs)
  | _=>None
  end.

Lemma back a w gs : rev (inputs a (w::gs))=request a (length gs) w::rev (inputs a gs).
Proof. cbn [inputs]. rewrite rev_app_distr. reflexivity. Qed.

Lemma generated a gs : decode (rev (inputs a gs))=Some (table a gs).
Proof.
  induction gs as [|w gs ih];[reflexivity|].
  rewrite back. cbn [request exposed submit decode]. now rewrite ih.
Qed.

Lemma inverse a gs rs : decode rs=Some (table a gs) -> rs=rev (inputs a gs).
Proof.
  induction gs as [|w gs ih] in rs|-*;destruct rs as [|r rs];try discriminate;try reflexivity.
  - destruct r;try discriminate. cbn [decode].
    destruct i;try discriminate;destruct (decode rs);discriminate.
  - rewrite back. destruct r;try discriminate. cbn [decode].
    destruct i;try discriminate. destruct (decode rs) eqn:read;[|discriminate].
    intro done. cbn [option_map table node exposed entry] in done.
    injection done. intros. subst. f_equal. now apply ih.
Qed.

Definition inspect_inputs rs :=
  match decode (rev rs) with
  | Some env=>inspect env
  | None=>None
  end.

Theorem recognize rs a gs :
  inspect_inputs rs=Some (a,gs) <->
    normal a gs /\ rs=inputs a gs /\ valid gs.
Proof.
  unfold inspect_inputs. split.
  - destruct (decode (rev rs)) as [env|] eqn:ok;[|discriminate].
    intro yes. apply whole in yes as [shape [-> good]]. split;[assumption|].
    split;[|assumption]. apply inverse in ok. apply (f_equal (@rev _)) in ok.
    now rewrite !rev_involutive in ok.
  - intros [shape [-> good]]. rewrite generated,whole. auto.
Qed.

Theorem check rs a gs f env :
  inspect_inputs rs=Some (a,gs) /\ ComposeAdmit.limit a gs<=f /\ env=table a gs <->
  normal a gs /\ rs=inputs a gs /\ check_declarations f [] rs=Accept env.
Proof.
  rewrite recognize. split.
  - intros [[shape [-> good]] [room ->]]. rewrite ComposeAdmit.public. auto.
  - intros [shape [-> ok]]. rewrite ComposeAdmit.public in ok. tauto.
Qed.

Theorem output rs a gs f env :
  inspect_inputs rs=Some (a,gs) ->
  (check_declarations f [] rs=Accept env <->
   ComposeAdmit.limit a gs<=f /\ inspect env=Some (a,gs)).
Proof.
  rewrite recognize. intros [shape [-> good]].
  rewrite ComposeAdmit.public,whole. tauto.
Qed.

Definition run f rs :=
  match inspect_inputs rs with
  | Some (a,gs)=>if ComposeAdmit.limit a gs<=?f then Some (table a gs) else None
  | None=>None
  end.

Theorem public f rs env :
  run f rs=Some env <->
  (exists a gs,rs=inputs a gs) /\ check_declarations f [] rs=Accept env.
Proof.
  unfold run. split.
  - destruct (inspect_inputs rs) as [[a gs]|] eqn:ok;[|discriminate].
    destruct (Nat.leb_spec (ComposeAdmit.limit a gs) f);[|discriminate].
    intro yes. injection yes as <-. apply recognize in ok as [_ [-> good]].
    split;[now exists a,gs|rewrite ComposeAdmit.public;auto].
  - intros [(a & gs & ->) yes].
    apply ComposeAdmit.public in yes as [good [room ->]].
    destruct (proj2 (complete (table a gs))
      (conj (ex_intro _ a (ex_intro _ gs eq_refl)) (proj2 (ComposeCert.cert a gs) good)))
      as (b & ys & parsed).
    unfold inspect_inputs. rewrite generated,parsed.
    apply whole in parsed as [shape [same _]].
    assert (inv:inputs a gs=inputs b ys).
    { pose proof (generated a gs) as dec. rewrite same in dec.
      apply inverse in dec. apply (f_equal (@rev _)) in dec. now rewrite !rev_involutive in dec. }
    assert (ok:check_declarations f [] (inputs b ys)=Accept (table a gs)).
    { rewrite <-inv,ComposeAdmit.public. auto. }
    apply ComposeAdmit.public in ok as [_ [limit _]].
    now rewrite (proj2 (Nat.leb_le _ _) limit),same.
Qed.

Theorem certifies f rs env : run f rs=Some env -> certifiable env.
Proof.
  rewrite public. intros [(a & gs & ->) yes].
  apply ComposeAdmit.public in yes as [good [_ ->]]. now apply ComposeCert.cert.
Qed.

Print Assumptions back.
Print Assumptions generated.
Print Assumptions inverse.
Print Assumptions recognize.
Print Assumptions check.
Print Assumptions output.
Print Assumptions public.
Print Assumptions certifies.
