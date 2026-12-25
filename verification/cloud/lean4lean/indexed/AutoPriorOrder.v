(** Finite reference search. Only distinct names selected from visible
    keys can occur. Search by length, stopping at the first successful
    length, with no assumption on the order of declarations in the table. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import PickTable.
From Joint Require PickRead.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition equal (x y:name) : {x=y}+{x<>y}.
Proof.
  destruct (name_eqb x y) eqn:test.
  - left. now apply name_eqb_eq.
  - right. intro same. subst y. rewrite name_eqb_refl in test. discriminate.
Defined.

Definition keys env := nodup equal (map decl_name env).

Lemma present env n d : find_decl n env=Some d -> In n (keys env).
Proof.
  unfold keys. rewrite nodup_In. induction env as [|x xs ih];[discriminate|].
  cbn [find_decl map In]. destruct (name_eqb n (decl_name x)) eqn:test.
  - left. symmetry. now apply name_eqb_eq.
  - intro yes. right. now apply ih.
Qed.

Lemma bound ns a env gs : PickRead.accept ns a env=Some gs ->
  separate ns /\ incl ns (keys env) /\ length ns<=length (keys env).
Proof.
  rewrite PickRead.slice. intros (nd & len & _ & vis).
  assert (sub:incl ns (keys env)).
  { intros n m. destruct (@PickRead.present ns n m) as [i hit].
    apply PickRead.position in hit as [lt ->].
    destruct (@PickRead.lookup ns a env gs i vis ltac:(lia)) as [w lookup].
    now apply (present lookup). }
  split;[assumption|]. split;[assumption|now apply NoDup_incl_length].
Qed.

Fixpoint orders (pool:list name) k :=
  match k with
  | 0=>[[]]
  | S j=>flat_map (fun n=>map (cons n) (orders (remove equal n pool) j)) pool
  end.

Lemma listed pool k ns : In ns (orders pool k) <->
  length ns=k /\ separate ns /\ incl ns pool.
Proof.
  unfold separate. revert ns pool. induction k as [|k ih];intros ns pool.
  - destruct ns as [|n ns];cbn [orders In length].
    + split;[intros;split;[reflexivity|split;[apply NoDup_nil|intros y []]]|auto].
    + split;[intros [eq|[]];discriminate|intros [eq _];discriminate].
  - cbn [orders]. rewrite in_flat_map. split.
    + intros [n [mem hit]]. apply in_map_iff in hit as [xs [<- sub]].
      rewrite ih in sub. destruct sub as [len [nd sub]]. cbn [length].
      split;[lia|]. split.
      * constructor;[|assumption]. intro bad. specialize (sub n bad).
        apply in_remove in sub. tauto.
      * intros m [<-|x];[assumption|]. specialize (sub m x). now apply in_remove in sub.
    + destruct ns as [|n xs];[intros [eq _];discriminate|].
      cbn [length]. rewrite NoDup_cons_iff. intros [len [[fresh nd] sub]].
      exists n. split;[apply sub;now left|]. apply in_map. apply ih.
      split;[lia|]. split;[assumption|].
      intros m mem. apply in_in_remove;[congruence|apply sub;now right].
Qed.

Section Scan.
Context {A:Type} (try_row:list name -> option A).

Fixpoint first (rows:list (list name)) :=
  match rows with
  | []=>None
  | ns::rest=>
    match try_row ns with
    | Some out=>Some (ns,out)
    | None=>first rest
    end
  end.

Lemma success rows ns out : first rows=Some (ns,out) ->
  In ns rows /\ try_row ns=Some out.
Proof.
  induction rows as [|names rows ih];[discriminate|]. cbn [first].
  destruct (try_row names) eqn:t.
  - intro ok. injection ok as -> ->. auto using in_eq.
  - intro ok. apply ih in ok. cbn [In]. tauto.
Qed.

Lemma failure rows : first rows=None -> forall ns,In ns rows -> try_row ns=None.
Proof.
  induction rows as [|names rows ih];[intros _ ns []|]. cbn [first].
  destruct (try_row names) eqn:t;[discriminate|].
  intros empty ns [<-|mem];[assumption|now apply ih].
Qed.

Fixpoint shortest pool k :=
  match k with
  | 0=>first [[]]
  | S j=>
    match shortest pool j with
    | Some x=>Some x
    | None=>first (orders pool (S j))
    end
  end.

Lemma sound pool k ns out : shortest pool k=Some (ns,out) ->
  try_row ns=Some out /\ length ns<=k.
Proof.
  induction k as [|j ih].
  - intro ok. apply success in ok as [[<-|[]] hit]. now split.
  - cbn [shortest]. destruct (shortest pool j) as [[other result]|] eqn:t.
    + intro yes. destruct (ih yes). split;auto;lia.
    + intro yes. apply success in yes as [m hit]. apply listed in m as [size _].
      split;auto;lia.
Qed.

Lemma none pool k : shortest pool k=None ->
  forall ns,separate ns -> incl ns pool -> length ns<=k -> try_row ns=None.
Proof.
  induction k as [|j ih].
  - intros empty ns nd sub le. apply (failure empty). change (In ns (orders pool 0)).
    apply listed. split;[lia|auto].
  - cbn [shortest]. destruct (shortest pool j);[discriminate|].
    intros empty ns nd sub le. destruct (le_dec (length ns) j).
    + apply ih;assumption || reflexivity.
    + apply (failure empty). apply listed. split;[lia|auto].
Qed.

Theorem smallest pool k ns out : shortest pool k=Some (ns,out) ->
  forall other result,separate other -> incl other pool ->
    try_row other=Some result -> length ns<=length other.
Proof.
  induction k as [|j ih].
  - intro ok. apply success in ok as [[<-|[]] _]. intros. apply Nat.le_0_l.
  - cbn [shortest]. destruct (shortest pool j) as [[other result]|] eqn:t.
    + apply ih.
    + intros ok xs value nd sub hit. apply success in ok as [m _].
      apply listed in m as [size _].
      destruct (le_dec (length xs) j);[|lia].
      pose proof (@none pool j t xs nd sub l). congruence.
Qed.
End Scan.

Print Assumptions present.
Print Assumptions bound.
Print Assumptions listed.
Print Assumptions success.
Print Assumptions failure.
Print Assumptions sound.
Print Assumptions none.
Print Assumptions smallest.
