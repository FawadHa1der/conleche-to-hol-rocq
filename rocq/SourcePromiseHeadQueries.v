(** Head inspection queries only the constant selected by getAppFn.
    Constructor, unfolding, reducibility-hint and eta-shape predicates
    retain their exact source decisions without reading other slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex CachedGuards SourcePromiseQueryProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseHeadQueries.
Module Q:=SourcePromiseQueryProgram.
Definition constructor e:Q.Program bool:=match getAppFn e with
 |EConst name _=>Q.constant bool name(fun found=>Q.ret bool(match found with Some(CICtor _ _ _)=>true|_=>false end))
 |_=>Q.ret bool false end.
Definition hint e:Q.Program ReducibilityHint:=match getAppFn e with
 |EConst name _=>Q.constant ReducibilityHint name(fun found=>Q.ret ReducibilityHint(match found with Some(CIDefn _ _ h)=>h|_=>HintOpaque end))
 |_=>Q.ret ReducibilityHint HintOpaque end.
Definition unfoldable e:Q.Program bool:=match getAppFn e with
 |EConst name levels=>Q.constant bool name(fun found=>Q.ret bool(match found with Some(CIDefn cv _ _)=>Nat.eqb(length levels)(length(cv_lparams cv))|_=>false end))
 |_=>Q.ret bool false end.
Definition eta e:Q.Program bool:=match getAppFn e with
 |EConst name _=>Q.constant bool name(fun found=>Q.ret bool(match found with Some(CICtor _ np nf)=>Nat.eqb(length(getAppArgs e))(np+nf)|_=>false end))
 |_=>Q.ret bool false end.
Theorem constructor_exact fe e:Q.interpret bool(constructor e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedGuards.isCtorAppC fe e.
Proof. unfold constructor,CachedGuards.isCtorAppC;destruct(getAppFn e);reflexivity. Qed.
Theorem hint_exact fe e:Q.interpret ReducibilityHint(hint e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedGuards.headHintC fe e.
Proof. unfold hint,CachedGuards.headHintC;destruct(getAppFn e);reflexivity. Qed.
Theorem unfoldable_exact fe e:Q.interpret bool(unfoldable e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedGuards.unfoldableHeadC fe e.
Proof. unfold unfoldable,CachedGuards.unfoldableHeadC;destruct(getAppFn e);reflexivity. Qed.
Theorem eta_exact fe e:Q.interpret bool(eta e)(SourceIndex.find fe)(SourceIndex.rawTable fe)=CachedGuards.etaCtorShapeC fe e.
Proof. unfold eta,CachedGuards.etaCtorShapeC;destruct(getAppFn e);reflexivity. Qed.
End SourcePromiseHeadQueries.
Print Assumptions SourcePromiseHeadQueries.eta_exact.
