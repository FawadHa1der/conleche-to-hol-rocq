(** Once the translated syntax of a supported history parses, further
    head-let analysis cannot change that syntax. The declarative
    equations are recovered from the translation. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchAlias PrefixMatchStream.
From Joint Require SingletonBridge LimitGate PrefixMatchDelta.
From Peel Require Strip Cert.
From Zeta Require Sweep.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition reader k ds tr E:=Cert.reader (Sweep.table k ds) tr E.

Lemma intact k y e : read [] 1 (Strip.bare y)=Some e -> Sweep.reduce k y=y.
Proof.
  induction k as [|k ih] in y|-*;[reflexivity|].
  destruct y;try reflexivity;try discriminate.
  intro h. cbn [Sweep.reduce]. f_equal. now apply ih.
Qed.

Lemma fixed k n y e : read [] 1 (Strip.bare (Sweep.reduce k y))=Some e ->
  Sweep.reduce (k+n) y=Sweep.reduce k y.
Proof.
  induction k as [|k ih] in y|-*;[apply intact|].
  destruct y;try reflexivity.
  - intro h. cbn [Nat.add Sweep.reduce]. f_equal. exact (ih _ h).
  - intro h. cbn [Nat.add Sweep.reduce]. f_equal. exact (ih _ h).
Qed.

Lemma plain_fixed k n d v :
  read_plain (Strip.strip (Sweep.convert k d))=Some v ->
  Sweep.convert (k+n) d=Sweep.convert k d.
Proof.
  destruct d as [i [|p ps] ty [x|] kind hint];try reflexivity.
  destruct x,kind;try reflexivity.
  unfold read_plain. destruct (LimitGate.signature _);[|discriminate].
  cbn [Sweep.convert Strip.strip HeadStep.row decl_value decl_kind_of decl_params read].
  destruct (read [] 0 x1);[|discriminate].
  destruct (read [] 1 (Strip.bare (Sweep.reduce k x2))) eqn:ok;[|discriminate].
  intros _. now rewrite (@fixed k n x2 _ ok).
Qed.

Lemma unchanged k n ds : chunks ds -> forall tr,scan (Sweep.guide k ds)=Some tr ->
  Sweep.table (k+n) ds=Sweep.table k ds.
Proof.
  induction 1 as [|f ds _ ih|ds s i ps ty e _ ih];intros tr hit;[reflexivity| |].
  - assert (same: forall m,Sweep.guide m (issued f++ds)=issued f++Sweep.guide m ds).
    { intros m. destruct f as [[]|];reflexivity. }
    rewrite same,PrefixMatchDelta.block_read in hit.
    destruct (scan (Sweep.guide k ds)) as [ts|];[|discriminate].
    unfold Sweep.table in *. rewrite !map_app,(ih ts eq_refl).
    destruct f as [[]|];reflexivity.
  - pose (d:=entry s i ps ty e).
    assert (kind:width (Strip.strip (Sweep.convert k d))=plain).
    { unfold d. destruct s,ps,e;reflexivity. }
    change (scan (Strip.strip (Sweep.convert k d)::Sweep.guide k ds)=Some tr) in hit.
    cbn [scan] in hit. rewrite kind in hit.
    destruct (read_plain _) as [v|] eqn:ok;[|discriminate].
    destruct (scan (Sweep.guide k ds)) as [ts|];[|discriminate].
    change (Sweep.convert (k+n) d::Sweep.table (k+n) ds=Sweep.convert k d::Sweep.table k ds).
    now rewrite (@plain_fixed k n d _ ok),(ih ts eq_refl).
Qed.

Theorem stable k m ds tr E : k<=m -> chunks ds -> reader k ds tr E ->
  Sweep.table m ds=Sweep.table k ds /\ reader m ds tr E.
Proof.
  intros le pieces cert. replace m with (k+(m-k)) by lia.
  unfold reader. rewrite (@unchanged k _ _ pieces tr (parsed cert)). auto.
Qed.

Lemma zero ds : Sweep.table 0 ds=ds.
Proof.
  induction ds as [|d ds ih];[reflexivity|].
  change (Sweep.convert 0 d::Sweep.table 0 ds=d::ds). rewrite ih.
  destruct d as [i [|p ps] ty [x|] kind hint];try reflexivity. destruct x,kind;reflexivity.
Qed.

Theorem conservative k ds tr E : chunks ds -> Cert.reader ds tr E -> reader k ds tr E.
Proof.
  intros pieces old.
  assert (base:reader 0 ds tr E) by (unfold reader;now rewrite zero).
  exact (proj2 (@stable 0 k ds tr E (Nat.le_0_l _) pieces base)).
Qed.

Lemma signature k d : LimitGate.signature (Sweep.convert k d)=LimitGate.signature d.
Proof.
  destruct d as [i [|p ps] ty [x|] kind hint];try reflexivity. destruct x,kind;reflexivity.
Qed.

Theorem recover k ds tr E : reader k ds tr E ->
  SingletonBridge.same_names ds E /\ NoDup (map decl_name ds) /\
  (forall n,PrefixMatch.signature_at ds E n) /\
  (exists dfs,rules (Sweep.guide k ds)=Some dfs /\
    forall df,venv_defeqs E df <-> In df dfs) /\ SingletonBridge.sound E.
Proof.
  intro st. destruct (Cert.recover st) as (names & unique & types & eqs & sound).
  split.
  - intro n. specialize (names n). rewrite Sweep.lookup in names.
    destruct (find_decl n ds);cbn in names;intuition congruence.
  - split.
    + unfold Sweep.table in unique. rewrite map_map in unique.
      replace (map decl_name ds) with (map (fun x=>decl_name (Sweep.convert k x)) ds)
        by (apply map_ext;apply Sweep.label). exact unique.
    + split;[|auto]. intro n. specialize (types n).
      unfold PrefixMatch.signature_at in *. rewrite Sweep.lookup in types.
      destruct (find_decl n ds), (venv_constants E n);try exact types.
      now rewrite <-(signature k).
Qed.

Print Assumptions intact.
Print Assumptions fixed.
Print Assumptions plain_fixed.
Print Assumptions unchanged.
Print Assumptions stable.
Print Assumptions zero.
Print Assumptions conservative.
Print Assumptions signature.
Print Assumptions recover.
