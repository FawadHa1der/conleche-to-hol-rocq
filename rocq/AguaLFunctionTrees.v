(** Exact function-result and skipped-stack-check trees. Keys use binary N
    for the same unbounded natural numbers used by Lean; function names in
    the port are their UTF-8 byte strings, as represented by Rocq string. *)
From Stdlib Require Import Lists.List Strings.String Strings.Ascii Bool.Bool NArith.NArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaL AguaLCompileContext AguaLAllocationUses AguaLActualTemps AguaLFunctionAllocation.
Import ListNotations AguaLCompileContext AguaLAllocationUses AguaLActualTemps AguaLFunctionAllocation.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLFunctionTrees.
Inductive ntree := TLeaf | TNode : ntree -> N -> nat -> ntree -> ntree.
Fixpoint treeFind k t := match t with TLeaf=>None | TNode l key v r=>
  if N.ltb k key then treeFind k l else if N.eqb k key then Some v else treeFind k r end.
Fixpoint treeInsert k v t := match t with
| TLeaf=>Some (TNode TLeaf k v TLeaf)
| TNode l key value r=>if N.ltb k key then option_map (fun l=>TNode l key value r) (treeInsert k v l)
  else if N.eqb k key then None else option_map (fun r=>TNode l key value r) (treeInsert k v r) end.
Fixpoint treeAll (f:N->nat->bool) t := match t with TLeaf=>true|TNode l k v r=>treeAll f l && f k v && treeAll f r end.
Fixpoint nameCode s : N := match s with EmptyString=>0%N|String b s=>(N.of_nat (nat_of_ascii b)+1+257*nameCode s)%N end.
Fixpoint resultsTree p := match p with []=>Some TLeaf|(f,fd)::p=>
  match resultsTree p with Some t=>treeInsert (nameCode f) (statementResults (AguaL.body fd)) t|None=>None end end.
Definition resultsTable p := match resultsTree p with Some t=>t|None=>TLeaf end.
Definition resultOf t default f := match treeFind (nameCode f) t with Some n=>n|None=>default end.
Definition stackOf t f := match treeFind (nameCode f) t with Some n=>n|None=>0 end.
Fixpoint statementNeed sk s := match s with
| AguaL.Seq a b | AguaL.Ite _ a b=>Nat.max (statementNeed sk a) (statementNeed sk b)
| AguaL.While _ a=>statementNeed sk a|AguaL.Call _ f _=>stackOf sk f|_=>0 end.
Definition frameless fd := negb (stmtCalls (AguaL.body fd)) &&
  forallb (fun x=>match lookupAlloc x (functionAllocation fd) with Some _=>true|None=>false end) (seq 0 (AguaL.nlocals fd)) &&
  Nat.eqb (tempsS (functionAllocation fd) (statementResults (AguaL.body fd)) (AguaL.body fd)) 0.
Definition skipsCheck entry f fd := negb (String.eqb f entry) && negb (stmtCalls (AguaL.body fd)) && negb (frameless fd).
Fixpoint stackTree entry p := match p with []=>Some TLeaf|(f,fd)::p=>
  match stackTree entry p with None=>None|Some t=>if skipsCheck entry f fd then treeInsert (nameCode f) (functionFrame fd) t else Some t end end.
Definition stackTable entry p := match stackTree entry p with Some t=>t|None=>TLeaf end.
Lemma tree_all_find f t k v : treeAll f t=true -> treeFind k t=Some v -> f k v=true.
Proof.
  induction t as [|l IHl key value r IHr]; [discriminate|]. cbn [treeAll treeFind]; rewrite !andb_true_iff.
  intros [[L V] R]; destruct (N.ltb k key); [apply IHl; exact L|].
  destruct (N.eqb k key) eqn:E; [intro H; inversion H; subst value; apply N.eqb_eq in E; subst key; exact V|apply IHr; exact R].
Qed.
Lemma tree_insert_find t k v t' : treeInsert k v t=Some t' -> treeFind k t'=Some v.
Proof.
  revert t'; induction t as [|l IHl key value r IHr]; intros t' H; cbn [treeInsert] in H.
  - inversion H; subst; cbn [treeFind]; rewrite N.ltb_irrefl,N.eqb_refl; reflexivity.
  - destruct (N.ltb k key) eqn:Lt.
    + destruct (treeInsert k v l) as [l'|] eqn:E; [|discriminate]. inversion H; subst; cbn [treeFind]; rewrite Lt; apply IHl; reflexivity.
    + destruct (N.eqb k key) eqn:Eq; [discriminate|]. destruct (treeInsert k v r) as [r'|] eqn:E; [|discriminate].
      inversion H; subst; cbn [treeFind]; rewrite Lt,Eq; apply IHr; reflexivity.
Qed.
Lemma frameless_locals fd : frameless fd=true -> forall x,x<AguaL.nlocals fd ->
  exists r,lookupAlloc x (functionAllocation fd)=Some r.
Proof.
  unfold frameless; rewrite !andb_true_iff; intros [[Leaf All] Temps] x X.
  apply forallb_forall with (x:=x) in All; [|apply in_seq; lia].
  destruct (lookupAlloc x (functionAllocation fd)); [eauto|discriminate].
Qed.
End AguaLFunctionTrees.
