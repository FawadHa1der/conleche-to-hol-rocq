(** A conservative history reader for metadata immediately under
    monomorphic definition lambdas. The original semantic reader
    rejects every nonempty tagged table, even with valid references.
    Keep this distinction separate from executable admission. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf
  CallReader PrefixMatchRead PrefixMatch PrefixMatchBridge PrefixMatchAlias
  PrefixMatchStream MotiveDeclHistory SeedTower ComposeData ComposeTable.
From Joint Require SingletonBridge LimitGate PrefixMatchDelta ComposeCert BottomAdmit.
From Peel Require Strip Lookup Hidden.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma unparsed a j w : read_plain (Hidden.item a j w)=None.
Proof.
  unfold read_plain. destruct (LimitGate.signature _);[|reflexivity].
  change (option_map (fun x=>VDDef (Build_VDefVal v x)) (read [] 0 (Hidden.tagged a w))=None).
  unfold Hidden.tagged. cbn [read]. now rewrite BottomAdmit.read_header.
Qed.

Lemma rejected a w gs : scan (Hidden.rows a (w::gs))=None.
Proof.
  change (join (read_plain (Hidden.item a (length gs) w)) (scan (Hidden.rows a gs))=None).
  now rewrite unparsed.
Qed.

Theorem old a gs : certifiable (Hidden.rows a gs) <-> gs=[].
Proof.
  split.
  - intros (tr & E & st). pose proof (parsed st) as hit.
    destruct gs as [|w gs];[reflexivity|]. rewrite rejected in hit. discriminate.
  - intros ->. exists [],venv_empty. exact PrefixMatchBridge.start.
Qed.

(** The extension still obtains the full sequence of declarations,
    including equations, from syntax alone. *)
Definition reader env tr E:=certified (Strip.erase env) tr E.

Lemma intact d v : read_plain d=Some v -> Strip.strip d=d.
Proof.
  destruct d as [i [|p ps] ty [x|] k h];try reflexivity.
  destruct x,k;try reflexivity. destruct x2;try reflexivity.
  unfold read_plain. destruct (LimitGate.signature _);[|discriminate].
  cbn [decl_kind_of decl_value decl_params read]. destruct (read [] 0 x1);discriminate.
Qed.

Lemma unchanged ds : chunks ds -> forall tr,scan ds=Some tr -> Strip.erase ds=ds.
Proof.
  induction 1 as [|f ds _ ih|ds s n ps ty e _ ih];intros tr hit;[reflexivity| |].
  - rewrite PrefixMatchDelta.block_read in hit. destruct (scan ds) as [ts|];[|discriminate].
    unfold Strip.erase in *. rewrite map_app,(ih ts eq_refl). destruct f as [[]|];reflexivity.
  - assert (kind:width (entry s n ps ty e)=plain) by (destruct s;reflexivity).
    cbn [scan] in hit. rewrite kind in hit.
    destruct (read_plain _) as [v|] eqn:step;[|discriminate].
    destruct (scan ds) as [ts|];[|discriminate].
    change (Strip.strip (entry s n ps ty e)::Strip.erase ds=entry s n ps ty e::ds).
    now rewrite (@intact _ _ step),(ih ts eq_refl).
Qed.

Theorem conservative ds tr E : chunks ds -> certified ds tr E -> reader ds tr E.
Proof.
  intros pieces st. unfold reader. now rewrite (@unchanged ds pieces tr (parsed st)).
Qed.

Lemma signature d : LimitGate.signature (Strip.strip d)=LimitGate.signature d.
Proof.
  destruct d as [i [|p ps] ty [x|] k h];try reflexivity. destruct x,k;reflexivity.
Qed.

Theorem recover ds tr E : reader ds tr E ->
  SingletonBridge.same_names ds E /\ NoDup (map decl_name ds) /\
  (forall n,PrefixMatch.signature_at ds E n) /\
  (exists dfs,rules (Strip.erase ds)=Some dfs /\
    forall df,venv_defeqs E df <-> In df dfs) /\ SingletonBridge.sound E.
Proof.
  intro st. destruct (PrefixMatchBridge.recover st) as (_ & [names unique types eqs] & sound).
  split.
  - intro n. specialize (names n). rewrite Lookup.lookup in names.
    destruct (find_decl n ds);cbn in names;intuition congruence.
  - split.
    + unfold Strip.erase in unique. rewrite map_map in unique.
      replace (map decl_name ds) with (map (fun x=>decl_name (Strip.strip x)) ds)
        by (apply map_ext;apply Lookup.label). exact unique.
    + split;[|auto]. intro n. specialize (types n).
      unfold PrefixMatch.signature_at in *. rewrite Lookup.lookup in types.
      destruct (find_decl n ds), (venv_constants E n);try exact types.
      now rewrite <-signature.
Qed.

Theorem transfer a gs tr E :
  reader (Hidden.rows a gs) tr E <-> certified (table a gs) tr E.
Proof. unfold reader. now rewrite Hidden.recover. Qed.

Theorem cert a gs :
  (exists tr E,reader (Hidden.rows a gs) tr E) <-> valid gs.
Proof. unfold reader. rewrite Hidden.recover. apply ComposeCert.cert. Qed.

Theorem realized a gs : realizable (Strip.erase (Hidden.rows a gs)) <-> valid gs.
Proof. rewrite Hidden.recover. apply ComposeCert.realized. Qed.

Theorem program b gs w :
  (exists tr E,reader (Hidden.rows (D b) gs) tr E /\
    VHasType E 0 [] (ComposeCert.invoke w (VLam (A b) (VBVar 0))) (A (D b))) <->
  valid gs /\ below (length gs) w.
Proof. unfold reader. rewrite Hidden.recover. apply ComposeCert.program. Qed.

Print Assumptions unparsed.
Print Assumptions rejected.
Print Assumptions old.
Print Assumptions intact.
Print Assumptions unchanged.
Print Assumptions conservative.
Print Assumptions signature.
Print Assumptions recover.
Print Assumptions transfer.
Print Assumptions cert.
Print Assumptions realized.
Print Assumptions program.
