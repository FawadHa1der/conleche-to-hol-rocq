(** Read-only local overlays answer their own names before querying the
    worker view. Its proved below-bound invariant discharges the widened
    index bound used by the source overlay; no hidden base entry is added. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourcePromiseLocalIndex
 SourcePromiseLocalQueries SourcePromiseQueryProgram SourcePromiseQuerySubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseOverlayQueries.
Module Q:=SourcePromiseQueryProgram.
Module L:=SourcePromiseLocalIndex.
Theorem find_overlay fe added name:SourceIndexBelow.Below fe->
 SourceIndex.find(SourceIndex.overlay fe added)name=
 match find_const added name with Some ci=>Some ci|None=>SourceIndex.find fe name end.
Proof.
 intros[Empty Bounded];unfold SourceIndex.find,SourceIndex.overlay.
 cbn[SourceIndex.ovl SourceIndex.indexedFind SourceIndex.index SourceIndex.visibleBelow].
 rewrite Empty,app_nil_r;destruct added as[|ci rest];[reflexivity|].
 cbn[find_const];destruct(Name_eqb(ci_name ci)name);[reflexivity|].
 destruct(find_const rest name);[reflexivity|].
 unfold SourceIndex.indexedFind;cbn[SourceIndex.index SourceIndex.visibleBelow].
 destruct(SourceIndex.getIndex(SourceIndex.index fe)name)as[[counter item]|]eqn:Found;[|reflexivity].
 specialize(Bounded name counter item Found).
 assert(Old:(counter<?SourceIndex.visibleBelow fe)=true)by(apply Nat.ltb_lt;exact Bounded).
 assert(New:(counter<?SourceIndex.visibleBelow fe+length(ci::rest))=true)by(apply Nat.ltb_lt;cbn[length];lia).
 rewrite Old,New;reflexivity.
Qed.
Theorem local_find constants tables added name:
 Q.interpret(option ConstantInfo)(L.find added name)constants tables=
 match find_const added name with Some ci=>Some ci|None=>constants name end.
Proof. induction added;[reflexivity|cbn[L.find find_const];destruct(Name_eqb(ci_name a)name);[reflexivity|exact IHadded]]. Qed.
Definition withOverlay A added(program:Q.Program A):=SourcePromiseQuerySubstitution.substitute A program(L.find added)SourcePromiseLocalQueries.raw.
Theorem exact A fe added program:SourceIndexBelow.Below fe->
 Q.interpret A(withOverlay A added program)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 Q.interpret A program(SourceIndex.find(SourceIndex.overlay fe added))(SourceIndex.rawTable(SourceIndex.overlay fe added)).
Proof.
 intro Below;unfold withOverlay;rewrite SourcePromiseQuerySubstitution.exact;apply Q.congruent.
 - intro name;rewrite local_find,find_overlay;[reflexivity|exact Below].
 - intro name;reflexivity.
Qed.
End SourcePromiseOverlayQueries.
Print Assumptions SourcePromiseOverlayQueries.exact.
