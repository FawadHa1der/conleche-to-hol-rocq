(** Restricting a heap to the finite checked compiler table preserves its
    declared arrays and every global. This is a representation operation;
    behavioral correspondence is proved separately under syntax WF. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLTable AguaLDeclaredHeap.
Import ListNotations AguaLTable AguaLDeclaredHeap.
Set Implicit Arguments.
Module AguaLHeapRestriction.
Record HeapEq t (a b:AguaL.mem) : Prop := {
  heap_eq_bytes : forall id,dom8 t id=true -> AguaL.bytes a id=AguaL.bytes b id;
  heap_eq_words : forall id,dom64 t id=true -> AguaL.words a id=AguaL.words b id;
  heap_eq_globals : forall id,AguaL.globals a id=AguaL.globals b id
}.
Definition StateEq t a b := HeapEq t (AguaL.heap a) (AguaL.heap b) /\
  forall x,AguaL.locals a x=AguaL.locals b x.
Definition restrictHeap t m := AguaL.Mem
  (fun a=>if dom8 t a then AguaL.bytes m a else [])
  (fun a=>if dom64 t a then AguaL.words m a else []) (AguaL.globals m).
Theorem restrict_declared t m : DeclaredHeap t (restrictHeap t m).
Proof. constructor; intros a Outside; cbn [restrictHeap AguaL.bytes AguaL.words]; rewrite Outside; reflexivity. Qed.
Theorem restrict_equivalent t m : HeapEq t m (restrictHeap t m).
Proof. constructor; intros a; cbn [restrictHeap AguaL.bytes AguaL.words AguaL.globals]; [intro D; rewrite D|intro D; rewrite D|]; reflexivity. Qed.
Lemma heap_eq_refl t m : HeapEq t m m.
Proof. constructor; reflexivity. Qed.
Lemma heap_eq_sym t a b : HeapEq t a b -> HeapEq t b a.
Proof. intros [Bytes Words Globals]; constructor; intros; symmetry; auto. Qed.
Lemma heap_eq_trans t a b c : HeapEq t a b -> HeapEq t b c -> HeapEq t a c.
Proof. intros [AB AW AG] [BC BW BG]; constructor.
  - intros id Dom; rewrite (AB id Dom); apply BC,Dom.
  - intros id Dom; rewrite (AW id Dom); apply BW,Dom.
  - intro id; rewrite AG; apply BG.
Qed.
Lemma state_eq_refl t s : StateEq t s s.
Proof. split; [apply heap_eq_refl|reflexivity]. Qed.
Lemma state_eq_sym t a b : StateEq t a b -> StateEq t b a.
Proof. intros [Heap Locals]; split; [apply heap_eq_sym,Heap|intro x; symmetry; apply Locals]. Qed.
Definition ResultEq {A} t (a b:AguaL.result (A*AguaL.state)) := match a,b with
| AguaL.Ok (v,s),AguaL.Ok (w,u)=>v=w /\ StateEq t s u
| AguaL.Error e,AguaL.Error f=>e=f|_,_=>False end.
Definition RunEq t (a b:AguaL.result (list X64Words.X64Words.word*AguaL.mem)) := match a,b with
| AguaL.Ok (vs,m),AguaL.Ok (ws,n)=>vs=ws /\ HeapEq t m n
| AguaL.Error e,AguaL.Error f=>e=f|_,_=>False end.
Lemma result_eq_ok {A} t (v:A) a b : StateEq t a b -> ResultEq t (AguaL.Ok (v,a)) (AguaL.Ok (v,b)).
Proof. intro Eq; split; [reflexivity|exact Eq]. Qed.
Lemma result_eq_bind {A B} t (a b:AguaL.result (A*AguaL.state)) (f g:A->AguaL.state->AguaL.result (B*AguaL.state)) :
  ResultEq t a b -> (forall v s u,StateEq t s u -> ResultEq t (f v s) (g v u)) ->
  ResultEq t (AguaL.bind a (fun '(v,s)=>f v s)) (AguaL.bind b (fun '(v,s)=>g v s)).
Proof. destruct a as [[v s]|e],b as [[w u]|f0]; cbn [ResultEq AguaL.bind]; try contradiction;
  [intros [-> Eq] Next; apply Next,Eq|intros -> _; reflexivity]. Qed.
Print Assumptions restrict_equivalent.
End AguaLHeapRestriction.
