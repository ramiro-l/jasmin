	.att_syntax
	.text
	.p2align	5
	.global	run_sum_array
	.type	run_sum_array, %function
run_sum_array:
	movq	%rsp, %rax
	leaq	-104(%rsp), %rsp
	andq	$-16, %rsp
	movq	%rax, 96(%rsp)
	movq	%rdi, (%rsp)
	incq	%rdi
	movq	%rdi, 8(%rsp)
	incq	%rdi
	movq	%rdi, 16(%rsp)
	incq	%rdi
	movq	%rdi, 24(%rsp)
	incq	%rdi
	movq	%rdi, 32(%rsp)
	incq	%rdi
	movq	%rdi, 40(%rsp)
	incq	%rdi
	movq	%rdi, 48(%rsp)
	incq	%rdi
	movq	%rdi, 56(%rsp)
	incq	%rdi
	movq	%rdi, 64(%rsp)
	incq	%rdi
	movq	%rdi, 72(%rsp)
	incq	%rdi
	movq	%rdi, 80(%rsp)
	incq	%rdi
	movq	%rdi, 88(%rsp)
	movq	$12, %rsi
	movq	%rsp, %rdi
	call	sum_array
	movq	96(%rsp), %rsp
	ret
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
