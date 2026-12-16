(** A persistent slice can be created only on the miss arm with CTL[1]
    actually zero. Its offset and length passed the subtract-before-add
    guard in lit_hash. The guard bounds the masked offset, not its tier. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaSchema AguaLArenaPool AguaLArenaPoolResolve AguaLArenaStringReadCode
  AguaLArenaLitHashFunction AguaLArenaGrowHash AguaLReadOnlyCalls
  AguaLArenaUniverseListInternCode AguaLArenaStringInternCode
  AguaLPendingSliceRows AguaLPendingSlicePush AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaSchema AguaLArenaPool AguaLArenaPoolResolve AguaLArenaStringReadCode
  AguaLArenaLitHashFunction AguaLArenaGrowHash AguaLReadOnlyCalls
  AguaLArenaUniverseListInternCode AguaLArenaStringInternCode
  AguaLPendingSliceRows AguaLPendingSlicePush.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceIntern.
Local Notation P := AguaCheckerSourceProgram.
Lemma codeHash : lookup P "lit_hash" = Some exactLitHash.
Proof. reflexivity. Qed.
Lemma internL : lookup P "intern_lit" = Some (exactUniverseListIntern
  "lit_hash" "lit_find" "lit_push" (W 536870912) (W 2684354560)).
Proof. reflexivity. Qed.
Lemma internS : lookup P "intern_lit_str" = Some (exactUniverseListIntern
  "lit_hash" "lit_find_str" "lit_push_str" (W 536870912) (W 2684354560)).
Proof. reflexivity. Qed.
Lemma internU : lookup P "intern_ls" = Some (exactUniverseListIntern
  "lit_hash" "ls_find" "ls_push" (W 0) (W 2147483648)).
Proof. reflexivity. Qed.
Lemma internN : lookup P "intern_nstr" = Some (exactStringIntern
  "lit_hash" "nstr_find" "nstr_push" (W 67108864) (W 2214592512)).
Proof. reflexivity. Qed.
Definition readers f := existsb (String.eqb f)
  ["limbs_eq";"lit_find";"lit_find_str";"lit_match";"lit_match_str";
   "ls_find";"ls_match";"nstr_find";"nstr_match"].
Lemma read_closed : ReadOnlyClosed readers P.
Proof. apply read_only_program_closed. vm_compute;reflexivity. Qed.
Lemma one_ne_zero : W 1 <> W 0.
Proof. discriminate. Qed.
Local Opaque AguaCheckerSourceProgram W U.
Lemma hash k o n s vs t :
  invoke P (exec P k) "lit_hash" [o;n] s = Ok (vs,t) ->
  t = s /\ U (poolIndex o) + U n <= 1099511627776.
Proof.
  intro Run. split; [exact (proj2 (lit_hash_invoke _ _ _ _ _ _ _ _ codeHash Run))|].
  destruct (@invoke_body _ _ _ _ _ _ _ _ codeHash Run) as (r & last & Body & _).
  destruct k as [|k]; [discriminate|].
  cbn [exec exactLitHash body step evalE bind] in Body.
  set (seed := setLoc (State (heap s) (localsInit [o;n])) 3 fnvSeed) in Body.
  destruct (step P (exec P k) (sliceResolve 0 1 4 5) seed)
    as [[signal mid]|err] eqn:Guard; cbn [bind] in Body; [|discriminate].
  exact (proj2 (proj2 (slice_resolve_success P (exec P k) 0 1 4 5 seed signal mid
    ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Guard))).
Qed.

(** The nested push has the real interner's predecessor fuel, the
    interner's input heap, the actual offset, length and parent prefix. *)
Definition Inserted k f m writer prefix i o n :=
  i = count (layout f) m (W 0) /\
  U (poolIndex o) + U n <= 1099511627776 /\
  ld64 m (tier0 1) (W 1) = Ok (W 0) /\
  exists p h j s vs t, k = Datatypes.S p /\ heap s = m /\
    invoke P (exec P p) writer (W 0 :: List.app prefix [o;n;h;j]) s = Ok (vs,t).
Definition PairWriter f writer := forall (mark : Form -> word -> word -> word -> Prop) k u o n h j s vs t,
  (u = W 0 \/ u = W 1) ->
  invoke P (exec P k) writer [u;o;n;h;j] s = Ok (vs,t) ->
  (u = W 0 -> mark f (count (layout f) (heap s) (W 0)) o n) ->
  Good mark (heap s) -> Good mark (heap t).
Lemma writerL : PairWriter Lit "lit_push".
Proof.
  intros mark k u o n h j s vs t.
  exact (literals mark _ _ k u o n h j s vs t codeL).
Qed.
Lemma writerS : PairWriter Lit "lit_push_str".
Proof.
  intros mark k u o n h j s vs t.
  exact (literals mark _ _ k u o n h j s vs t codeS).
Qed.
Lemma writerU : PairWriter Ls "ls_push".
Proof. exact levels. Qed.

Local Opaque exec invoke ld64 X64Words.eqb.
Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
    setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac take_call H answers mid Run :=
  lazymatch type of H with
  | context [invoke ?p ?cont ?name ?args ?st] =>
    destruct (invoke p cont name args st) as [[answers mid]|] eqn:Run;
      [|discriminate H]
  end.
Local Ltac hit H :=
  lazymatch type of H with
  | context [X64Words.eqb ?v (W 0)] =>
    destruct (X64Words.eqb v (W 0));reduce H
  end.
Section Interner.
Variable mark : Form -> word -> word -> word -> Prop.
Lemma pair f name reader writer pb sb k o n s vs t :
  lookup P name = Some (exactUniverseListIntern "lit_hash" reader writer pb sb) ->
  readers reader = true -> PairWriter f writer ->
  invoke P (exec P k) name [o;n] s = Ok (vs,t) ->
  (forall i, Inserted k f (heap s) writer [] i o n -> mark f i o n) ->
  Good mark (heap s) -> Good mark (heap t).
Proof.
  intros Code Read Write Run Fresh Before.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code Run) as (r & last & Body & _ & End).
  subst t. destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  unfold exactUniverseListIntern,universeListInternBody,universeListInternHash,
    universeListInternTail,universeListScratch,universeListFindCall,universeListHit,
    universeListOpen,universeListPushCall,universeListReturn in Body.
  cbn [body] in Body. reduce Body.
  take_call Body hv hashed Hash. destruct (hash _ _ _ _ _ _ Hash) as [Eq Bound].
  subst hashed. reduce Body.
  take_call Body lv low Find. pose proof (read_only_call _ _ _ _ _ _ _ _ read_closed Read Find) as Same.
  subst low. reduce Body. hit Body.
  2: { injection Body as _ End. subst last. exact Before. }
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [mode|err] eqn:Mode;
    reduce Body; [|discriminate].
  destruct (X64Words.eqb mode (W 0)) eqn:Off; reduce Body.
  - apply X64Words.eqb_spec in Off. subst mode.
    take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
    refine (Write mark k (W 0) o n _ _ _ pv pushed (or_introl eq_refl) Push _ Before).
    intros _. apply Fresh. split; [reflexivity|]. split; [exact Bound|]. split; [exact Mode|].
    exists k. do 5 eexists. split; [reflexivity|]. split; [|exact Push]. reflexivity.
  - take_call Body sv high FindS.
    pose proof (read_only_call _ _ _ _ _ _ _ _ read_closed Read FindS) as Same.
    subst high. reduce Body. hit Body.
    + take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
      exact (Write mark k (W 1) o n _ _ _ pv pushed (or_intror eq_refl) Push
        (fun E => False_rect _ (one_ne_zero E)) Before).
    + injection Body as _ End. subst last. exact Before.
Qed.
Lemma named k parent o n s vs t :
  invoke P (exec P k) "intern_nstr" [parent;o;n] s = Ok (vs,t) ->
  (forall i, Inserted k Nstr (heap s) "nstr_push" [parent] i o n -> mark Nstr i o n) ->
  Good mark (heap s) -> Good mark (heap t).
Proof.
  intros Run Fresh Before.
  destruct (@invoke_body _ _ _ _ _ _ _ _ internN Run) as (r & last & Body & _ & End).
  subst t. destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  unfold exactStringIntern,stringInternBody,stringInternHash,stringInternTail,
    stringScratch,stringFindCall,stringHit,stringOpen,stringPushCall,stringReturn in Body.
  cbn [body] in Body. reduce Body.
  take_call Body hv hashed Hash. destruct (hash _ _ _ _ _ _ Hash) as [Eq Bound].
  subst hashed. reduce Body.
  take_call Body lv low Find.
  pose proof (read_only_call readers P k "nstr_find" _ _ _ _ read_closed eq_refl Find) as Same.
  subst low. reduce Body. hit Body.
  2: { injection Body as _ End. subst last. exact Before. }
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [mode|err] eqn:Mode;
    reduce Body; [|discriminate].
  destruct (X64Words.eqb mode (W 0)) eqn:Off; reduce Body.
  - apply X64Words.eqb_spec in Off. subst mode.
    take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
    refine (names mark k (W 0) parent o n _ _ _ pv pushed (or_introl eq_refl) Push _ Before).
    intros _. apply Fresh. split; [reflexivity|]. split; [exact Bound|]. split; [exact Mode|].
    exists k. do 5 eexists. split; [reflexivity|]. split; [|exact Push]. reflexivity.
  - take_call Body sv high FindS.
    pose proof (read_only_call readers P k "nstr_find" _ _ _ _ read_closed eq_refl FindS) as Same.
    subst high. reduce Body. hit Body.
    + take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
      exact (names mark k (W 1) parent o n _ _ _ pv pushed (or_intror eq_refl) Push
        (fun E => False_rect _ (one_ne_zero E)) Before).
    + injection Body as _ End. subst last. exact Before.
Qed.
End Interner.
End AguaLPendingSliceIntern.
Print Assumptions AguaLPendingSliceIntern.hash AguaLPendingSliceIntern.pair
  AguaLPendingSliceIntern.named.
