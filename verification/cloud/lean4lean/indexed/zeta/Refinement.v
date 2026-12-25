(** Analysis fuel is independent of checker fuel. A larger scan
    may discover new relays. Once the probe has an answer it cannot
    lose it, even if a spent finite path grows into a cycle. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadPump.
From Bridge Require Observe Chronology.
From Live Require Suspend Probe.
From Peel Require Strip Lookup Refine.
From Zeta Require Sweep Reader.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition pending y :=
  match y with ELet _ _ _ _ _=>true | _=>false end.

Lemma intact k y : pending (Strip.bare y)=false -> Sweep.reduce k y=y.
Proof.
  induction k as [|k ih] in y|-*;[reflexivity|].
  destruct y;try reflexivity;try discriminate. intro h.
  cbn [Sweep.reduce]. f_equal. now apply ih.
Qed.

Lemma fixed k l y : k<=l -> pending (Strip.bare (Sweep.reduce k y))=false ->
  Sweep.reduce l y=Sweep.reduce k y.
Proof.
  induction k as [|k ih] in y,l|-*;[intro;apply intact|].
  destruct l as [|l];intro le;[lia|].
  destruct y;try reflexivity;intro h;cbn [Sweep.reduce];f_equal;apply ih;[lia|exact h|lia|exact h].
Qed.

Section Increase.
Variables (k l:nat) (env:environment).
Hypothesis le:k<=l.
Local Abbreviation earlier := (Sweep.guide k env).
Local Abbreviation later := (Sweep.guide l env).

Lemma unchanged n :
  find_decl n later=find_decl n earlier \/
  (read earlier n=None /\ Suspend.peek earlier n=None).
Proof.
  unfold read,Suspend.peek,Sweep.guide. rewrite !Lookup.lookup,!Sweep.lookup.
  destruct (find_decl n env) as [[d [|p ps] ty [x|] r h]|];try (left;reflexivity).
  destruct x,r;try (left;reflexivity).
  cbn [option_map Sweep.convert Strip.strip row].
  destruct (pending (Strip.bare (Sweep.reduce k x2))) eqn:more.
  - right. destruct (Strip.bare (Sweep.reduce k x2));try discriminate. now split.
  - left. now rewrite (@fixed k l x2 le more).
Qed.

Lemma known n a : read earlier n=Some a -> read later n=Some a.
Proof.
  destruct (unchanged n) as [eq|[no _]];[unfold read;now rewrite eq|congruence].
Qed.

Lemma carry w ds r : path earlier w ds r -> path later w ds r.
Proof.
  induction 1 as [w|n t u ds r get sub ih];[constructor|].
  eapply move;[exact (@known n _ get)|exact ih].
Qed.

Theorem extend w ds r : decide earlier w=Some (ds,r) ->
  decide later w=option_map (fun q=>(ds++fst q,snd q)) (decide later r).
Proof.
  rewrite HeadDecision.finite_iff. intros [route _]. apply carry in route.
  destruct (decide later r) as [[es v]|] eqn:next.
  - apply HeadDecision.finite_iff in next as [sub done].
    apply HeadDecision.finite_iff. split;[exact (HeadPump.chain route sub)|exact done].
  - apply (proj1 (HeadDecision.exact _ _ None)) in next.
    apply (proj2 (HeadDecision.exact _ _ None)). exact (HeadPump.before route next).
Qed.

Lemma spent m w ds : scan earlier m w=Some (ds,Spent) ->
  scan later m w=Some (ds,Spent).
Proof.
  induction m as [|m ih] in w,ds|-*;[trivial|].
  destruct w as [|n t];[discriminate|]. cbn [scan].
  destruct (read earlier n) as [[| |u]|] eqn:get;try discriminate.
  rewrite (@known n _ get).
  destruct (scan earlier m (u++t)) as [[es z]|] eqn:sub;[|discriminate].
  intro h. injection h as <- ->. now rewrite (ih _ _ sub).
Qed.

Theorem loop w : decide earlier w=None -> decide later w=None.
Proof.
  rewrite !HeadDecision.infinite_iff. intros many m.
  destruct (many m) as [ds hit]. exists ds. now apply spent.
Qed.

Lemma finish r beta o : final earlier r -> Probe.inspect earlier r true beta=Some o ->
  final later r /\ Probe.inspect later r true beta=Some o.
Proof.
  destruct r as [|n t];[auto|]. unfold Probe.inspect,Observe.inspect,Probe.extra.
  cbn [final]. destruct (unchanged n) as [eq|[no missing]].
  - unfold read,Suspend.peek. now rewrite eq;auto.
  - rewrite no,missing. discriminate.
Qed.

Theorem classify w o :
  Probe.classify earlier w=Some o -> Probe.classify later w=Some o.
Proof.
  unfold Probe.classify. destruct (decide earlier w) as [[ds r]|] eqn:hit.
  - destruct (Nat.ltb_spec (length ds) normal_whnf_rounds) as [small|over].
    + apply HeadDecision.finite_iff in hit as [route done]. intro old.
      destruct (@finish r _ _ done old) as [last same].
      now rewrite (proj2 (@HeadDecision.finite_iff _ _ _ _) (conj (carry route) last)),
        (proj2 (Nat.ltb_lt _ _) small).
    + rewrite (@extend w ds r hit).
      destruct (decide later r) as [[es v]|];[|trivial].
      cbn [option_map fst snd]. rewrite length_app.
      now rewrite (proj2 (Nat.ltb_ge (length ds + length es) normal_whnf_rounds) ltac:(lia)).
  - now rewrite (@loop w hit).
Qed.
End Increase.

Theorem monotone k l env w o :
  k<=l -> Chronology.ordered env ->
  Refine.run (Sweep.table k env) w=Some o ->
  Refine.run (Sweep.table l env) w=Some o.
Proof.
  intros le ord. rewrite !Refine.fast by now apply Sweep.chronological.
  exact (@classify k l env le w o).
Qed.

Lemma zero env w : Refine.run (Sweep.table 0 env) w=Refine.run env w.
Proof. now rewrite Reader.zero. Qed.

Corollary conservative k env w o : Chronology.ordered env ->
  Refine.run env w=Some o -> Refine.run (Sweep.table k env) w=Some o.
Proof.
  intros order. rewrite <-(@zero env w) at 1.
  exact (@monotone 0 k env w o (Nat.le_0_l _) order).
Qed.

Print Assumptions intact.
Print Assumptions fixed.
Print Assumptions unchanged.
Print Assumptions known.
Print Assumptions carry.
Print Assumptions extend.
Print Assumptions spent.
Print Assumptions loop.
Print Assumptions finish.
Print Assumptions classify.
Print Assumptions monotone.
Print Assumptions zero.
Print Assumptions conservative.
