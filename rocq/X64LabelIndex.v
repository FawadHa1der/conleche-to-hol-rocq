(** A label index for checking the entire assembly in the VM.
    Keep shared prefixes in a binary trie, in source byte order. Each
    byte contributes all eight bits, so a label can be a prefix of another
    label and even the empty string has its own slot. The stored offset is
    independent of the address where the image is loaded. *)
From Stdlib Require Import Lists.List Strings.Ascii Strings.String ZArith.ZArith.
Import ListNotations.
Unset Implicit Arguments.
Module X64LabelIndex.

Fixpoint key (name : string) : list bool :=
  match name with
  | EmptyString => []
  | String (Ascii a b c d e f g h) rest =>
      a :: b :: c :: d :: e :: f :: g :: h :: key rest
  end.

Lemma key_injective x y : key x = key y -> x = y.
Proof.
  revert y. induction x as [|[a b c d e f g h] xs IH];
    intros [|[i j k l m n o p] ys] Eq; cbn [key] in Eq; try discriminate.
  - reflexivity.
  - injection Eq as A B C D E F G H Tail.
    assert (xs = ys) by (apply IH; assumption). congruence.
Qed.

Inductive table :=
| Leaf
| Node (value : option Z) (zero one : table).
Definition empty := Leaf.

Definition root t := match t with Leaf => None | Node v _ _ => v end.
Definition child (bit : bool) t :=
  match t with Leaf => Leaf | Node _ l r => if bit then r else l end.

Fixpoint readKey (path : list bool) (t : table) : option Z :=
  match path with
  | [] => root t
  | bit :: rest => readKey rest (child bit t)
  end.

Fixpoint writeKey (path : list bool) (z : Z) (t : table) : table :=
  match path with
  | [] => Node (Some z) (child false t) (child true t)
  | bit :: rest =>
      let updated := writeKey rest z (child bit t) in
      if bit then Node (root t) (child false t) updated
      else Node (root t) updated (child true t)
  end.

Lemma read_empty path : readKey path empty = None.
Proof.
  induction path as [|bit rest IH]; [reflexivity|exact IH].
Qed.
Lemma read_written path z t : readKey path (writeKey path z t) = Some z.
Proof.
  revert t. induction path as [|bit rest IH]; intro t; [reflexivity|].
  destruct bit; cbn [readKey writeKey child]; apply IH.
Qed.
Lemma read_other path z t other : other <> path ->
  readKey other (writeKey path z t) = readKey other t.
Proof.
  revert t other. induction path as [|bit rest IH]; intros t [|b tail] Different.
  - contradiction.
  - destruct b; reflexivity.
  - destruct bit; reflexivity.
  - destruct bit,b; cbn [readKey writeKey child]; try reflexivity;
      apply IH; intro Same; subst tail; contradiction.
Qed.

Definition get (name : string) (t : table) : option Z := readKey (key name) t.
Definition insert (name : string) (z : Z) (t : table) : option table :=
  let path := key name in
  match readKey path t with
  | Some _ => None
  | None => Some (writeKey path z t)
  end.

Lemma get_empty name : get name empty = None.
Proof. exact (read_empty (key name)). Qed.
Lemma insert_reject name z t : insert name z t = None <-> exists old, get name t = Some old.
Proof.
  unfold insert, get. destruct (readKey (key name) t) as [old|].
  - split; [intro; exists old|intro]; reflexivity.
  - split; [discriminate|intros [old E]; discriminate].
Qed.
Lemma insert_fresh name z t u : insert name z t = Some u -> get name t = None.
Proof.
  unfold insert, get. destruct (readKey (key name) t); [discriminate|intro; reflexivity].
Qed.
Lemma insert_hit name z t u : insert name z t = Some u -> get name u = Some z.
Proof.
  unfold insert, get. destruct (readKey (key name) t); [discriminate|].
  intro Added. inversion Added; subst. apply read_written.
Qed.
Lemma insert_miss name z t u other :
  insert name z t = Some u -> other <> name -> get other u = get other t.
Proof.
  unfold insert, get. destruct (readKey (key name) t); [discriminate|].
  intros Added Different. inversion Added; subst. apply read_other.
  intro Equal. apply Different. exact (key_injective other name Equal).
Qed.
Lemma insert_ok name z t u : insert name z t = Some u ->
  forall other v, get other u = Some v <-> get other t = Some v \/ (name,z) = (other,v).
Proof.
  intros Added other v. destruct (string_dec other name) as [Same|Different].
  - subst other. rewrite (insert_hit name z t u Added), (insert_fresh name z t u Added).
    split; [intro Equal; right|intros [Equal|Equal]]; congruence.
  - rewrite (insert_miss name z t u other Added Different).
    split; [intro Equal; now left|intros [Equal|Equal]; congruence].
Qed.

(** Tail recursion keeps the VM stack independent of the number of labels.
    Distinct labels at the same offset are permitted. *)
Fixpoint build_from (pairs : list (string * Z)) (initial : table) : option table :=
  match pairs with
  | [] => Some initial
  | (name,z) :: rest =>
      match insert name z initial with
      | None => None
      | Some next => build_from rest next
      end
  end.
Definition build (pairs : list (string * Z)) : option table := build_from pairs empty.

Lemma build_from_ok pairs t u : build_from pairs t = Some u ->
  NoDup (map fst pairs) /\
  (forall name, In name (map fst pairs) -> get name t = None) /\
  forall name z, get name u = Some z <-> get name t = Some z \/ In (name,z) pairs.
Proof.
  revert t. induction pairs as [|[name z] pairs IH]; intros t Built;
    cbn [build_from] in Built.
  - inversion Built; subst. split; [constructor|]. split.
    + intros name Member. contradiction.
    + intros name z. cbn [In]. tauto.
  - destruct (insert name z t) as [next|] eqn:Added; [|discriminate].
    destruct (IH next Built) as [Unique [Fresh Find]].
    assert (Absent : ~ In name (map fst pairs)).
    { intro Member. pose proof (Fresh name Member).
      pose proof (insert_hit name z t next Added). congruence. }
    cbn [map fst]. split; [constructor; assumption|]. split.
    + intros other [Same|Member].
      * subst other. exact (insert_fresh name z t next Added).
      * assert (Different : other <> name) by (intro Same; subst other; contradiction).
        rewrite <- (insert_miss name z t next other Added Different). exact (Fresh other Member).
    + intros other v. rewrite (Find other v), (insert_ok name z t next Added other v).
      cbn [In]. tauto.
Qed.

Theorem build_ok pairs t : build pairs = Some t ->
  NoDup (map fst pairs) /\
  forall name z, get name t = Some z <-> In (name,z) pairs.
Proof.
  intro Built. destruct (build_from_ok pairs empty t Built) as [Unique [_ Find]].
  split; [exact Unique|]. intros name z. rewrite (Find name z), get_empty.
  split; [intros [Impossible|Member]; [discriminate|exact Member]|intro Member; now right].
Qed.

Local Open Scope string_scope.
Example shared_address :
  match build [("ca",0%Z); ("ca_",0%Z); ("ca_f",8%Z)] with
  | Some t => (get "ca" t, get "ca_" t, get "ca_f" t, get "ca_x" t)
  | None => (None,None,None,None)
  end = (Some 0%Z, Some 0%Z, Some 8%Z, None).
Proof. vm_compute; reflexivity. Qed.
Example duplicate_label : build [("ca",0%Z); ("ca_",0%Z); ("ca",8%Z)] = None.
Proof. vm_compute; reflexivity. Qed.

End X64LabelIndex.
Print Assumptions X64LabelIndex.get_empty.
Print Assumptions X64LabelIndex.insert_hit.
Print Assumptions X64LabelIndex.insert_miss.
Print Assumptions X64LabelIndex.build_ok.
