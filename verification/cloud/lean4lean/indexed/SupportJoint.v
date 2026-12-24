(** Equality against an arbitrary reference, and a joint decision for
    two hidden levels. Neither procedure requires a depth bound. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import HiddenModel SupportCost SupportBoard SupportSample
  SupportSpectrum SupportLift SupportSurvey.

Definition same_dec (a b : list data) : {a=b}+{a<>b}.
Proof. unfold data. repeat decide equality. Defined.

Definition compare U e :=
  decide (learn U) (fun t => if same_dec (table U (grid U 1) e) t then true else false).

Theorem decision U e f : vlevel_wf U e -> vlevel_wf U f ->
  (run (compare U e) f = true <-> forall xs, val xs e = val xs f).
Proof.
  intros we wf. unfold compare. rewrite decides, (correct wf),<- (identical we wf).
  destruct (same_dec _ _);intuition discriminate.
Qed.

Fixpoint lookup i (ps:list (nat*nat)) :=
  match ps with
  | [] => 0
  | (j,x)::rest => if i =? j then x else lookup i rest
  end.

Lemma get i js f : In i js -> lookup i (map (fun j => (j,f j)) js) = f i.
Proof.
  induction js as [|j rest ih];cbn;[tauto|].
  destruct (Nat.eqb_spec i j);[subst;auto|]. intros [e|m];[congruence|auto].
Qed.

Definition point U s (a:data) h :=
  let b := Nat.max (fst a) h in
  map (fun i => if nth i s 0 =? 0 then 0 else
    match lookup i (snd a) with 0 => S (b+h) | S j => b-j end) (seq 0 U).
Definition pair U s (a b:data) := snapshot (fst a) (fst b) (evaluate (point U s a (fst b)) b).

Lemma coordinates U s u h : point U s (report U s u) h =
  board U s u (Nat.max (val s u) h) h.
Proof.
  unfold point,report,board,place. cbn [fst snd]. apply map_ext_in.
  intros i m. apply in_seq in m. destruct (Nat.eqb_spec (nth i s 0) 0);[reflexivity|].
  rewrite (get (i:=i) (js:=indices U s) (fun j => charge s j u) ltac:(apply enabled;lia)).
  reflexivity.
Qed.

Lemma paired U s u v : face U s s -> vlevel_wf U u -> vlevel_wf U v ->
  pair U s (report U s u) (report U s v) = read U s u v.
Proof.
  intros p wu wv. unfold pair,read. rewrite coordinates.
  f_equal. apply replay;[apply stays;auto;cbn [report fst];lia|exact wv].
Qed.

Fixpoint combine U ss (a b:list data) :=
  match ss,a,b with
  | s::rest,x::xs,y::ys => pair U s x y :: combine U rest xs ys
  | _,_,_ => []
  end.

Lemma rows U ss u v : incl ss (grid U 1) -> vlevel_wf U u -> vlevel_wf U v ->
  combine U ss (table U ss u) (table U ss v) = map (fun s => read U s u v) ss.
Proof.
  intros sub wu wv. induction ss as [|s rest ih];[reflexivity|].
  change (pair U s (report U s u) (report U s v) ::
    combine U rest (table U rest u) (table U rest v) =
    read U s u v :: map (fun s => read U s u v) rest).
  rewrite (paired (binary (sub s (or_introl eq_refl))) wu wv),ih;auto.
  intros x m. apply sub. now right.
Qed.

Definition joint U u v :=
  combine U (grid U 1) (follow (learn U) u) (follow (learn U) v).

Theorem two U u v : vlevel_wf U u -> vlevel_wf U v -> joint U u v = row U u v.
Proof.
  intros wu wv. unfold joint. rewrite (correct wu),(correct wv).
  apply rows;auto. apply incl_refl.
Qed.

Section Install.
Context {J:ranks} {K:width} {n:name} {v:VLevel} (ok:valid J K [(n,v)]).
Let E := world J K [(n,v)].
Let qs := joint (S (K n)) (J n) v.

Lemma row_exact : qs = profile J K [(n,v)].
Proof.
  destruct (proj2 ok n v (or_introl eq_refl)) as [wu wv].
  unfold qs,profile. rewrite (two wu wv). cbn [flat_map fst snd]. now rewrite app_nil_r.
Qed.

Theorem collapse_both : total qs = true <-> collapsed E.
Proof. rewrite row_exact. exact (collapse ok). Qed.

Theorem selector_both W x : vlevel_wf W x ->
  (test qs x = true <-> equal_selectors E W x).
Proof. intro w. rewrite row_exact. exact (SupportSpectrum.exact ok w). Qed.
End Install.

Print Assumptions same_dec.
Print Assumptions decision.
Print Assumptions get.
Print Assumptions coordinates.
Print Assumptions paired.
Print Assumptions rows.
Print Assumptions two.
Print Assumptions row_exact.
Print Assumptions collapse_both.
Print Assumptions selector_both.
