(** Local metadata equations for finite graph rows. These are one-step
    stored-column invariants, independent of the recursive denotation.
    Empty graphs satisfy them; append preservation is a separate obligation. *)
From Stdlib Require Import Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaLevelGraph
  AguaLArenaLevelGraphView AguaLArenaLevelDenotation.
Import X64Words X64CompilerBin AguaLArenaLevelGraph AguaLArenaLevelGraphView
  AguaLArenaLevelDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelMetadataEquations.
Definition boolWord (b:bool) := if b then W 1 else W 0.
Definition nodeMetadata graph node := match node with
| NodeZero=>W 0 | NodeParam _=>W 1
| NodeSucc u=>graphHasParam graph u
| NodeMax u v | NodeIMax u v=>evalBin BOr (graphHasParam graph u) (graphHasParam graph v)
end.
Definition MetadataEquations graph := forall h node d,
  levelView graph h=Some (node,d) -> d=nodeMetadata graph node.
Theorem metadata_equations_empty : MetadataEquations emptyLevelGraph.
Proof. intros h node d V; rewrite empty_level_view in V; discriminate. Qed.
Lemma bool_word_or a b : evalBin BOr (boolWord a) (boolWord b)=boolWord (a || b).
Proof. destruct a,b; reflexivity. Qed.
Theorem graph_hasparam_semantics N names graph h a : MetadataEquations graph ->
  LevelDenotes N names graph h a -> graphHasParam graph h=boolWord (treeHasParam N a).
Proof.
  intros Equations D; induction D;
    unfold graphHasParam at 1; rewrite H;
    rewrite (Equations _ _ _ H); cbn [nodeMetadata treeHasParam].
  - reflexivity.
  - exact IHD.
  - rewrite IHD1,IHD2; apply bool_word_or.
  - rewrite IHD1,IHD2; apply bool_word_or.
  - reflexivity.
Qed.
Print Assumptions graph_hasparam_semantics.
End AguaLArenaLevelMetadataEquations.
