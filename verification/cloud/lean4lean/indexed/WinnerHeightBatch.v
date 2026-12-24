(** A single adaptive dependency suffices for optimal identification.
    Ask all ones first, then submit the entire remaining batch without
    looking at any intermediate replies. *)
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
From Joint Require Import HiddenModel HiddenCount SupportLift SupportSurvey WinnerExact.
From Joint Require SupportMachine SupportSample.
From Joint Require Import WinnerHeight.
From Joint Require SupportCost.

Lemma charge d s i e c : In s (grid d 1) -> vlevel_wf d e ->
  i < d -> 0 < nth i s 0 -> val s e <= c ->
  val (boost d s i c) e - c = SupportCost.charge s i e.
Proof.
  intros m wf inside pos le. pose proof (SupportSample.binary m) as p.
  set (xs := boost d s i c).
  pose proof (@remains d s i c p pos) as f. fold xs in f.
  pose proof (@SupportCost.lower d s xs i e f wf) as lo.
  unfold xs in lo. rewrite amount,Nat.eqb_refl in lo by assumption. fold xs in lo.
  destruct (lt_dec (val s e) (val xs e)) as [gt|small];[|lia].
  destruct (SupportCost.active f wf gt) as (j & live & seen & pay & win).
  unfold xs in win. rewrite amount in win by assumption. fold xs in win.
  pose proof (@SupportCost.ceiling_charge d s j e p live seen wf). specialize (p j live).
  destruct (Nat.eqb_spec i j);[subst|];lia.
Qed.

Definition extra d s c := map (fun i => boost d s i c) (indices d s).
Definition tests d ss c := flat_map (fun s => s::extra d s c) ss.
Definition supports d := rev (grid d 1).
Definition schedule d c := tests d (supports d) c.
Definition remaining d c := List.tl (schedule d c).

Lemma ones_first d : exists rest, supports d = repeat 1 d :: rest.
Proof.
  unfold supports. induction d as [|d [r ih]];[now exists []|].
  change (exists l, rev (map (cons 0) (grid d 1) ++ map (cons 1) (grid d 1) ++ []) =
                     repeat 1 (S d)::l).
  rewrite app_nil_r,rev_app_distr,<-map_rev,ih. eexists. reflexivity.
Qed.

Lemma first d c : schedule d c = repeat 1 d :: remaining d c.
Proof.
  unfold remaining,schedule. destruct (ones_first d) as [rest eq]. now rewrite eq.
Qed.

Lemma cost d ss c : length (tests d ss c) = price d ss.
Proof.
  induction ss as [|s rest ih];[reflexivity|].
  change (S (length (extra d s c ++ tests d rest c)) = S (length (indices d s) + price d rest)).
  unfold extra. rewrite length_app,length_map,ih. reflexivity.
Qed.

Lemma reversed d ss : price d (rev ss) = price d ss.
Proof.
  induction ss as [|s rest ih];[reflexivity|]. cbn [rev].
  rewrite price_app,ih. cbn [price]. lia.
Qed.

Theorem length_exact d c : S (length (remaining d c)) = WinnerExact.budget d.
Proof.
  change (length (repeat 1 d :: remaining d c) = WinnerExact.budget d).
  rewrite <-first. unfold schedule,supports,WinnerExact.budget.
  now rewrite cost,reversed,SupportSurvey.budget.
Qed.

Lemma limit d c :
  bounded (ceiling_at d c) (schedule d c).
Proof.
  destruct d as [|d];[change (bounded 0 [[]]);repeat constructor|].
  unfold schedule,tests,supports,bounded. apply Forall_forall.
  intros x m. apply in_flat_map in m as [s [hit [<-|inside]]].
  - apply in_rev in hit. eapply Forall_impl;[|exact (SupportMachine.small hit)].
    cbn [ceiling_at]. cbn. intros;lia.
  - apply in_rev in hit. apply in_map_iff in inside as [i [<- _]].
    apply Forall_forall. intros x m. apply in_map_iff in m as [j [<- inside]].
    apply in_seq in inside. pose proof (SupportSample.binary hit (i:=j) ltac:(lia)).
    cbn [ceiling_at]. destruct (Nat.eqb_spec i j);lia.
Qed.

(** Assemble reports using a prefix of the buffer per support. *)
Definition offsets c (ids:list nat) ys :=
  map (fun p => (fst p, snd p - c)) (List.combine ids ys).

Fixpoint reports d ss c (replies:list nat) : list data :=
  match ss,replies with
  | s::rest,y::ys =>
    let ids := indices d s in
    (y,offsets c ids (firstn (length ids) ys)) ::
      reports d rest c (skipn (length ids) ys)
  | _,_ => []
  end.

Lemma extracted c (ids:list nat) f :
  offsets c ids (map f ids) = map (fun i => (i, f i - c)) ids.
Proof.
  induction ids;[reflexivity|]. cbn [map]. unfold offsets in *.
  cbn [map List.combine fst snd]. now rewrite IHids.
Qed.

Lemma slopes d s e c : In s (grid d 1) -> vlevel_wf d e -> val s e <= c ->
  offsets c (indices d s) (map (fun xs => val xs e) (extra d s c)) =
  map (fun i => (i,SupportCost.charge s i e)) (indices d s).
Proof.
  intros m wf le. unfold extra. rewrite map_map,extracted. apply map_ext_in.
  intros i hit. apply enabled in hit as [inside pos]. f_equal. now apply charge.
Qed.

Lemma records d ss e c : vlevel_wf d e -> incl ss (grid d 1) -> ones d e <= c ->
  reports d ss c (map (fun xs => val xs e) (tests d ss c)) = table d ss e.
Proof.
  intros wf sub le. induction ss as [|s rest ih];[reflexivity|].
  pose proof (sub s (or_introl eq_refl)) as m.
  change (reports d (s::rest) c (val s e :: map (fun xs => val xs e)
    (extra d s c ++ tests d rest c)) = report d s e :: table d rest e).
  rewrite map_app. cbn [reports]. set (pre := map (fun xs => val xs e) (extra d s c)).
  assert (size : length (indices d s) = length pre) by
    (unfold pre,extra;now rewrite !length_map).
  rewrite size,firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag. cbn [firstn skipn app].
  rewrite app_nil_r,ih by (intros x hit;apply sub;now right).
  unfold pre. rewrite (@slopes d s e c m wf);[reflexivity|].
  unfold ones in le. pose proof (SupportMachine.below m wf). lia.
Qed.

Definition decode d c ys xs := WinnerExact.evaluate d (supports d)
  (reports d (supports d) c (c::ys)) xs.

Theorem recover d e : vlevel_wf d e ->
  let c := val (repeat 1 d) e in
  let replies := map (fun xs => val xs e) (remaining d c) in
  forall xs, decode d c replies xs = val xs e.
Proof.
  intro wf. cbv zeta. intro xs. unfold decode.
  set (c := val (repeat 1 d) e).
  assert (eq : c :: map (fun ys => val ys e) (remaining d c) =
    map (fun ys => val ys e) (schedule d c)) by (rewrite first;reflexivity).
  rewrite eq. unfold schedule. rewrite records;[|exact wf| |apply le_n].
  - apply reconstruction;[assumption|]. destruct (SupportSample.covered d xs) as [s [m p]].
    exists s. exact (conj (proj1 (in_rev _ _) m) p).
  - intros y m. exact (proj2 (in_rev _ _) m).
Qed.

Print Assumptions charge.
Print Assumptions ones_first.
Print Assumptions first.
Print Assumptions cost.
Print Assumptions reversed.
Print Assumptions length_exact.
Print Assumptions limit.
Print Assumptions extracted.
Print Assumptions slopes.
Print Assumptions records.
Print Assumptions recover.
