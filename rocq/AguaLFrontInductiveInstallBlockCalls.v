(** Exact accepted-call decomposition of the original block installer. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontInductiveInstallCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontInductiveInstallCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallBlockCalls.
Local Opaque invoke exec U W add installIndTypes installIndCtors installIndRecs installIndPush.
Theorem install_block_allocate p k s signal final:
 step p k installIndAllocate s=Ok(signal,final)->exists values after,
 invoke p k "dind_alloc"[add(add(locals s 1)(locals s 3))(locals s 5)]s=Ok(values,after)/\
 step p k installIndTypes(setLocs after[7%nat]values)=Ok(signal,final).
Proof.
 intro Run;cbn[installIndAllocate installBlockCount step evalArgs evalE evalBin bind]in Run.
 destruct(invoke p k "dind_alloc"[add(add(locals s 1)(locals s 3))(locals s 5)]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 exists values,after;split;[reflexivity|exact Run].
Qed.
Local Transparent installIndTypes.
Theorem install_block_types p k s signal final:
 step p k installIndTypes s=Ok(signal,final)->exists values after,
 invoke p k "inst_types"[locals s 7;locals s 0;locals s 1;W 0]s=Ok(values,after)/\
 step p k installIndCtors(setLocs after[8%nat]values)=Ok(signal,final).
Proof.
 intro Run;cbn[installIndTypes step evalArgs evalE bind]in Run.
 destruct(invoke p k "inst_types"[locals s 7;locals s 0;locals s 1;W 0]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 exists values,after;split;[reflexivity|exact Run].
Qed.
Local Opaque installIndTypes.
Local Transparent installIndCtors.
Theorem install_block_ctors p k s signal final:
 step p k installIndCtors s=Ok(signal,final)->exists values after,
 invoke p k "inst_ctors"[add(locals s 7)(locals s 1);locals s 2;locals s 3;W 0]s=Ok(values,after)/\
 step p k installIndRecs(setLocs after[8%nat]values)=Ok(signal,final).
Proof.
 intro Run;cbn[installIndCtors step evalArgs evalE evalBin bind]in Run.
 destruct(invoke p k "inst_ctors"[add(locals s 7)(locals s 1);locals s 2;locals s 3;W 0]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 exists values,after;split;[reflexivity|exact Run].
Qed.
Local Opaque installIndCtors.
Local Transparent installIndRecs.
Theorem install_block_recs p k s signal final:
 step p k installIndRecs s=Ok(signal,final)->exists values after,
 invoke p k "inst_recs"[add(add(locals s 7)(locals s 1))(locals s 3);locals s 4;locals s 5;W 0]s=Ok(values,after)/\
 step p k installIndPush(setLocs after[8%nat]values)=Ok(signal,final).
Proof.
 intro Run;cbn[installIndRecs step evalArgs evalE evalBin bind]in Run.
 destruct(invoke p k "inst_recs"[add(add(locals s 7)(locals s 1))(locals s 3);locals s 4;locals s 5;W 0]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 exists values,after;split;[reflexivity|exact Run].
Qed.
Local Opaque installIndRecs.
Local Transparent installIndPush.
Theorem install_block_push p k s signal final:
 step p k installIndPush s=Ok(signal,final)->exists values after,
 invoke p k "decl_push"[W 6;W 0;locals s 7;add(add(locals s 1)(locals s 3))(locals s 5);locals s 6;W 0;W 0;W 0]s=Ok(values,after)/\
 signal=Returned[W 0]/\final=setLocs after[8%nat]values.
Proof.
 intro Run;cbn[installIndPush installBlockCount step evalArgs evalE evalBin bind]in Run.
 destruct(invoke p k "decl_push"[W 6;W 0;locals s 7;add(add(locals s 1)(locals s 3))(locals s 5);locals s 6;W 0;W 0;W 0]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 injection Run as Signal Final;exists values,after;split;[reflexivity|split;[symmetry;exact Signal|cbn[setLocs];symmetry;exact Final]].
Qed.
End AguaLFrontInductiveInstallBlockCalls.
Print Assumptions AguaLFrontInductiveInstallBlockCalls.install_block_push.
