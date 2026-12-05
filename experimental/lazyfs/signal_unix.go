//go:build linux || darwin

package main

import (
	"os"
	"os/signal"
	"syscall"
)

func signalNotifyImpl(c chan os.Signal) {
	signal.Notify(c, os.Interrupt, syscall.SIGTERM)
}
