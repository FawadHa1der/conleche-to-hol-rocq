(* HOL's typechecker allocates ?N from a process-wide counter. Reparsing
   one of these quotations can produce a different N for its single
   unconstrained type. Keep the original theorem and log both parses.
   Permit only a reversible variable-to-variable rename, never a type
   instantiation to a constructor or a change of a named variable. *)
let fresh_type_expected name parsed actual =
  let eligible = [
    "Source_cached_control.SOURCE_CACHED_WITH_EAGER_RUN";
    "Source_hoist_walk.SOURCE_H_MARK_LENGTH";
    "Source_hoist_measure.SOURCE_H_SKIP_MEASURE";
    "Source_shift_iota_lists.SOURCE_DEPTH_IOTA_INDICES";
    "Source_hoist_walk.SOURCE_H_MEASURE";
    "Source_hoist_walk.SOURCE_H_AT";
    "Source_hoist_walk.SOURCE_H_MARK"] in
  let generated ty =
    let s = dest_vartype ty in
    String.length s > 1 && s.[0] = '?' &&
    String.for_all (fun c -> c >= '0' && c <= '9')
      (String.sub s 1 (String.length s - 1)) in
  if aconv parsed actual || not (List.mem name eligible) then parsed else
  match List.filter generated (type_vars_in_term parsed),
        List.filter generated (type_vars_in_term actual) with
  | [src], [dst] when src <> dst ->
      let renamed = inst [dst,src] parsed in
      if not (aconv parsed (inst [src,dst] renamed) && aconv renamed actual)
      then failwith ("invalid generated type renaming " ^ name);
      Printf.printf "CLOUD_HOL_TYPE_RENAME\t%s\t%s\t%s\t%s\n%!"
        name (dest_vartype src) (dest_vartype dst) (encode parsed);
      renamed
  | _ -> failwith ("unexpected type-variable set " ^ name)

(* A recursive definition is originally parsed with one free head. Parsing
   the same text after registration gives different occurrences independent
   polymorphic instances. Reconstruct its declaration scope, with the same
   variable shared between the clauses. Always restore the parser, even on
   failure. No kernel type, constant or theorem is changed here. *)
let parse_declaration name quoted =
  let recursive_heads = [
    "Source_hoist_walk.SOURCE_H_AT", "source_hAt";
    "Source_hoist_walk.SOURCE_H_MARK", "source_hMark"] in
  if not (List.mem_assoc name recursive_heads) then parse_term quoted else
  let head = List.assoc name recursive_heads in
  if is_hidden head then failwith ("head already hidden " ^ name);
  let raw = Fun.protect ~finally:(fun () -> unhide_constant head)
    (fun () -> hide_constant head; parse_term quoted) in
  if is_hidden head then failwith ("parser not restored " ^ name);
  match frees raw with
  | [v] when fst (dest_var v) = head ->
      let c = mk_mconst (head,type_of v) in
      let closed = vsubst [c,v] raw in
      if frees closed <> [] || not (aconv (subst [v,c] closed) raw)
      then failwith ("invalid recursive binding " ^ name);
      Printf.printf "CLOUD_HOL_RECURSIVE_BIND\t%s\t%s\t%s\n%!" name head (encode raw);
      closed
  | _ -> failwith ("unexpected recursive declaration scope " ^ name)
