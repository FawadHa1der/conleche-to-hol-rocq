From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaLProtectedControlCell AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerPrepareReservedFrameNames:=["decl_declares";"decl_declares_go";"decl_key";"hn_clear";"hn_find";"hn_put";"hoist_any";"hoist_app";"hoist_apply";"hoist_block_go";"hoist_bucket";"hoist_chain";"hoist_close_go";"hoist_closure";"hoist_deps";"hoist_deps_of";"hoist_emit";"hoist_forall";"hoist_fvar";"hoist_index_go";"hoist_ins";"hoist_ix";"hoist_lam";"hoist_let";"hoist_names";"hoist_names_go";"hoist_nat_op_ground";"hoist_note";"hoist_proj";"hoist_rules_go";"hoist_targets_go";"hoist_walk";"hoist_zero";"hs_clear";"hs_find";"hs_put";"intern_nanon";"iw_alloc";"nanon_find";"nanon_push";"nat_div_mod_names";"nat_op_deps";"nat_op_names";"nat_op_pins";"nat_op_pins_a";"nat_op_pins_b";"nat_op_pins_c";"nat_op_record";"pin_at";"prep_back";"prep_back_rec";"prep_copy";"prep_copy_rec";"prep_find";"prep_front";"prep_rest";"prepare_prelude";"slice_has"].
Definition checkerPrepareReservedFrameCalls name:=existsb(String.eqb name)checkerPrepareReservedFrameNames.
Theorem checker_prepare_reserved_array_safe:
 arrayProgramSafeb 128 checkerPrepareReservedFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prepare_reserved_flag_safe:
 AguaLProtectedControlCell.controlProgramSafeb(W 1)checkerPrepareReservedFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_prepare_reserved_allowed:checkerPrepareReservedFrameCalls "prepare_prelude"=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_prepare_reserved_frame fuel s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"prepare_prelude"[]s=Ok(values,final)->
 words(heap final)(tier0 128)=words(heap s)(tier0 128)/\
 readWord(heap final)(tier0 1)(W 1)=readWord(heap s)(tier0 1)(W 1).
Proof.
 intro Run;split.
 - exact(call_array_preserved 128 checkerPrepareReservedFrameCalls AguaCheckerSourceProgram fuel "prepare_prelude"[]s values final
   (array_program_closed 128 checkerPrepareReservedFrameCalls AguaCheckerSourceProgram checker_prepare_reserved_array_safe)
   checker_prepare_reserved_allowed Run(tier0 128)eq_refl).
 - exact(AguaLProtectedControlCell.call_control_preserved(W 1)checkerPrepareReservedFrameCalls AguaCheckerSourceProgram fuel
   "prepare_prelude"[]s values final(AguaLProtectedControlCell.control_program_closed(W 1)checkerPrepareReservedFrameCalls
    AguaCheckerSourceProgram checker_prepare_reserved_flag_safe)checker_prepare_reserved_allowed Run).
Qed.
Print Assumptions checker_prepare_reserved_frame.
